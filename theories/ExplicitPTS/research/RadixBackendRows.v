From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace
 RAMPortGraft RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixBackendRecord RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module R := RadixBackendRecord.
Module W := RadixBackendWire.
Inductive side := AtReserved | AtEnd | AtArg | AtOp | ScopeReserved | ScopeEnd | ScopeArg | ScopeOp.
Inductive local : Set:=Next | Send | Empty | Tag(s:R.small) | Bound | Scan(p:side) | Look(p:side)
 | Returned(p:side) | LeftChild | Rejoin | Copy | BitBack(b:bool) | Copied | SaveEnd | SaveTag | SaveArg | SaveScopeTag | Payload | Finish | Packed.
Inductive label:Set:=Old(s:R.symbol)|New(s:local).
Definition positive s:=match s with Old x=>R.pos x|New (Returned _)|New Copied|New Empty|New Bound|New Payload|New(Tag _)|New Packed=>true|_=>false end.
Definition arity s:=match s with Old x=>R.aux x|New Empty=>0|New(Tag _)|New Next|New Copy|New(BitBack _)|New Finish=>1
 |New _=>2 end.
Definition hd h:=Old(R.Data h).
Definition freshdata {A:Set} h (args:list(term label A)):=node(hd h)args.
Definition root {A:Set} t:=@datum label hd A (fun _=>node(hd E)[]) t.
Definition ret {A:Set} p (t rs o:term label A):=equation(node(New(Returned p))[t;rs])o.
Definition copied {A:Set} (x y o:term label A):=equation(node(New Copied)[x;y])o.
Definition pack {A:Set}(source rows o:term label A):=equation(node(New Packed)[source;rows])o.
Definition on_leaf {A:Set} p (word rows o:term label A) :=match p with
 | AtReserved=>ret AtEnd (node(hd L)[word]) rows o
 | AtArg=>ret AtOp (node(hd L)[word]) rows o
 | AtEnd=>equation word (node(New Copy)[node(New SaveEnd)[rows;o]])
 | AtOp=>equation word (node(Old R.Inspect)[node(New SaveTag)[rows;o]])
 | ScopeReserved=>ret ScopeEnd (node(hd L)[word]) rows o
 | ScopeEnd=>ret ScopeArg (node(hd L)[word]) rows o
 | ScopeArg=>equation word (node(New Copy)[node(New SaveArg)[rows;o]])
 | ScopeOp=>equation word (node(Old R.Inspect)[node(New SaveScopeTag)[rows;o]]) end.
Definition table p n:option(graph label nat):=let v:=@var label nat in match p,n with
 | Old x,Old y=>option_map(place Old)(R.tab x y)
 | Old R.Proceed,New Next=>Some(equation(v 0)(node(New(Scan AtReserved))[node(New Empty)[];node(New Finish)[v 1]]))
 | Old(R.Data E),New Next=>Some(equation(node(hd E)[])(v 0))
 | Old(R.Data F),New(Scan k)=>Some(equation(v 1)(node(New(Scan k))[v 2;node(New LeftChild)[v 0;v 3]]))
 | Old(R.Data L),New(Scan k)=>Some(equation(v 0)(node(New(Look k))[v 1;v 2]))
 | Old(R.Data B),New(Look k)=>Some(ret k (node(hd L)[node(hd B)[]])(v 0)(v 1))
 | Old(R.Data E),New(Look k)=>Some(on_leaf k (node(hd E)[])(v 0)(v 1))
 | Old(R.Data(Digit x)),New(Look k)=>Some(on_leaf k (node(hd(Digit x))[v 0])(v 1)(v 2))
 | Old(R.Data E),New Copy=>Some(copied (node(hd E)[])(node(hd E)[])(v 0))
 | Old(R.Data(Digit x)),New Copy=>Some(equation(v 0)(node(New Copy)[node(New(BitBack x))[v 1]]))
 | New Copied,New(BitBack x)=>Some(copied (node(hd(Digit x))[v 0])(node(hd(Digit x))[v 1])(v 2))
 | New Copied,New SaveEnd=>Some(ret AtArg (node(hd L)[v 0])(node(New Bound)[v 1;v 2])(v 3))
 | Old(R.Short s),New SaveTag=>Some(ret AtReserved (node(hd L)[v 0])(node(New(Tag s))[v 1])(v 2))
 | New Copied,New SaveArg=>Some(ret ScopeOp (node(hd L)[v 0])(node(New Payload)[v 1;v 2])(v 3))
 | Old(R.Short s),New SaveScopeTag=>Some(ret ScopeReserved (node(hd L)[v 0])(node(New(Tag s))[v 1])(v 2))
 | New(Returned k),New LeftChild=>Some(equation(v 2)(node(New(Scan k))[v 1;node(New Rejoin)[v 0;v 3]]))
 | New(Returned k),New Rejoin=>Some(ret k (node(hd F)[v 0;v 2])(v 1)(v 3))
 | New(Returned _),New Finish=>Some(pack (v 0)(v 1)(v 2))
 | _,_=>None end.
Definition tested p n:=match p,n with Old _,Old _=>true|_,_=>match table p n with None=>true|Some g=>
 positive p && negb(positive n) && conserved(free_names g)(seq 0(arity p+arity n)) &&
 bound_ok g && graph_arity arity g && (size g<=?5) end end.
Lemma local_rows p n : tested p n=true.
Proof.
 destruct p as [p|p],n as [n|n];try reflexivity;destruct p,n;try destruct h;try destruct p;try destruct v;reflexivity.
Qed.
Lemma inherited x y:table(Old x)(Old y)=option_map(place Old)(R.tab x y).
Proof. destruct x,y;try destruct h;reflexivity. Qed.
Theorem signature : rules_well_formed positive arity table 5.
Proof.
 intros p n g T;pose proof(local_rows p n)as H;destruct p as [p|p],n as [n|n].
 { rewrite inherited in T;destruct(R.tab p n)as [z|]eqn:R0;try discriminate;inversion T;subst.
   destruct(embedded Old R.pos positive R.aux arity R.tab 4 p n z (fun _=>eq_refl)(fun _=>eq_refl)R.signature R0)
     as [P [N [W [D [A B]]]]];repeat split;auto;lia. }
 all:cbn [tested] in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
  destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok.

Qed.
Inductive field:=OpField(s:R.small)|EndField(bs:list bool)|ArgField(bs:list bool).
Fixpoint fields {A:Set} (xs:list field):term label A:=match xs with
 |[]=>node(New Empty)[]|OpField s::rs=>node(New(Tag s))[fields rs]
 |EndField bs::rs=>node(New Bound)[root(stream bs);fields rs]
 |ArgField bs::rs=>node(New Payload)[root(stream bs);fields rs] end.
Definition add_word bs (state:side*list field):side*list field:=let '(p,rs):=state in match p with
 |AtReserved=>(AtEnd,rs)|AtEnd=>(AtArg,EndField bs::rs)|AtArg=>(AtOp,rs)|AtOp=>(AtReserved,OpField (R.short bs)::rs)
 |ScopeReserved=>(ScopeEnd,rs)|ScopeEnd=>(ScopeArg,rs)|ScopeArg=>(ScopeOp,ArgField bs::rs)
 |ScopeOp=>(ScopeReserved,OpField(R.short bs)::rs)end.
Definition add_leaf w state:=match R.leaf_word w with None=>state|Some bs=>add_word bs state end.
Definition unfold_rows ws:=fold_right add_word (AtReserved,[]) ws.
Definition unfold_scope ws:=fold_right add_word (ScopeReserved,[]) ws.
Lemma input_columns ws k initial : fold_right add_leaf(initial,[])(map stream ws++repeat Blank k)=fold_right add_word(initial,[])ws.
Proof.
 rewrite fold_right_app;assert(Z:fold_right add_leaf(initial,[])(repeat Blank k)=(initial,[]))by(induction k;cbn;auto).
 rewrite Z;induction ws;[reflexivity|cbn [map fold_right];unfold add_leaf at 1;now rewrite R.word_read,IHws].
Qed.
Lemma four op arg e r state : fold_right add_word (AtReserved,state) [op;arg;e;r]=
 (AtReserved,OpField(R.short op)::EndField e::state).
Proof. reflexivity. Qed.
Lemma copy_word {A:Set} bs (o:term label A):
 W.path positive table (equation(root(stream bs))(node(New Copy)[o])) (1+2*length bs) (1+2*length bs)
    (copied (root(stream bs))(root(stream bs))o).
Proof.
 revert o;induction bs as [|b bs IH];intro o.
 - apply W.one,W.firing;reflexivity.
 - cbn [length];replace (1+2*S(length bs)) with (1+((1+2*length bs)+1)) by lia.
   eapply W.link;[apply W.one,W.firing;reflexivity|].
   eapply W.link;[apply (IH (node(New(BitBack b))[o]))|apply W.one,W.firing;reflexivity].
Qed.
Lemma inject_word {A:Set} bs (o:term label A) :
 W.path positive table (equation(root(stream bs))(node(Old R.Inspect)[o])) (1+2*length bs) (1+2*length bs)
   (equation(node(Old(R.Short(R.short bs)))[root(stream bs)])o).
Proof.
 revert o;induction bs as [|b bs IH];intro o.
 - apply W.one,W.firing;reflexivity.
 - cbn [length];replace (1+2*S(length bs)) with (1+((1+2*length bs)+1)) by lia.
   eapply W.link;[apply W.one,W.firing;reflexivity|].
   eapply W.link;[apply (IH (node(Old(R.Prepend b))[o]))|apply W.one,W.firing;reflexivity].
Qed.
Definition visiting {A:Set} t p rs (o:term label A):=equation(root t)(node(New(Scan p))[fields rs;o]).
Definition returned {A:Set} t st (o:term label A):=ret (fst st) (root t) (fields(snd st)) o.
Lemma leaf_rule {A:Set} bs p rs(o:term label A):
 W.hit positive table (equation(root(stream bs))(node(New(Look p))[rs;o])) 1 (on_leaf p(root(stream bs))rs o).
Proof. apply W.firing;destruct bs,p;reflexivity. Qed.
Theorem visit_bank {A:Set} h t:regular h t->Forall R.legal_leaf (words t)->forall p rs (o:term label A),exists d,
 W.path positive table (visiting t p rs o) d d (returned t (fold_right add_leaf (p,rs) (words t)) o) /\ d<=2*R.visits t.
Proof.
 induction 1 as [w|h l r L Left R Right];intros Good p rs o.
 - inversion Good as [|? ? [->|[bs ->]]];subst;cbn [words fold_right R.visits].
   + exists 2;split;[do 2(eapply W.step with (v:=1);[apply W.firing;reflexivity|]);constructor|cbn;lia].
   + unfold add_leaf,R.fee;rewrite R.word_read;destruct p.
     all:cbn [add_word fst snd returned].
     all:lazymatch goal with |- exists _,W.path _ _ (visiting _ ?p _ _) _ _ _ /\ _ =>
       first [exists (1+1);split;[eapply W.link;[apply W.one,W.firing;reflexivity|apply W.one;exact (@leaf_rule A bs p (fields rs) o)]|lia]|
       exists (1+(1+((1+2*length bs)+1)));split;[|lia];
       eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply W.one;exact (@leaf_rule A bs p (fields rs) o)|];
       eapply W.link;[first [apply copy_word|apply inject_word]|apply W.one,W.firing;reflexivity]] end.
 - cbn [words] in Good |- *;apply Forall_app in Good as [G H];rewrite fold_right_app.
   destruct(Right H p rs (node(New LeftChild)[root l;o]))as [dr [RunR WR]].
   destruct(fold_right add_leaf(p,rs)(words r))as [p' rs'] eqn:Er.
   destruct(Left G p' rs' (node(New Rejoin)[root r;o]))as [dl [RunL WL]].
   destruct(fold_right add_leaf(p',rs')(words l))as [p'' rs''] eqn:El.
   exists (1+(dr+(1+(dl+1))));split;[|cbn [R.visits];lia].
   eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact RunR|].
   eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact RunL|apply W.one,W.firing;reflexivity].
Qed.
Lemma padded_rows ws k : fold_right add_leaf (AtReserved,[]) (map stream ws++repeat Blank k)=unfold_rows ws.
Proof.
 rewrite fold_right_app;assert (Z:fold_right add_leaf (AtReserved,[]) (repeat Blank k)=(AtReserved,[])) by
  (induction k;cbn;auto).
 rewrite Z;unfold unfold_rows;induction ws;[reflexivity|cbn [map fold_right];unfold add_leaf at 1;now rewrite R.word_read,IHws].
Qed.
Definition finish {A:Set} b t (rs:side*list field) (o:term label A):=if b:bool then pack(root t)(fields(snd rs))o else equation(node(hd E)[])o.
Definition open {A:Set} b t(o:term label A):=if b:bool then equation(node(Old R.Proceed)[root t])(node(New Next)[o])
 else equation(node(hd E)[])(node(New Next)[o]).
Lemma continued {A:Set} b ws t h (o:term label A): regular h t->words t=map stream ws++repeat Blank(2^h-length ws)->
 exists d,W.path positive table (open b t o) d d (finish b t(unfold_rows ws)o) /\ d<=2*R.visits t+2.
Proof.
 intros Rg E;destruct b;[|exists 1;split;[apply W.one,W.firing;reflexivity|lia]].
 assert(G:Forall R.legal_leaf (words t)).
 { rewrite E;apply Forall_app;split;[apply Forall_map,Forall_forall;intros x _;right;eauto|
    apply Forall_forall;intros x H;apply repeat_spec in H;now left]. }
 destruct(visit_bank Rg G AtReserved [] (node(New Finish)[o]))as [d [Run Work]].
 rewrite E,padded_rows in Run;destruct(unfold_rows ws)as [p rs] eqn:Rows.
 exists (1+(d+1));split;[|lia]. eapply W.link;[apply W.one,W.firing;reflexivity|].
 eapply W.link;[exact Run|apply W.one,W.firing;reflexivity].
Qed.
Lemma forwarded {A B:Set} t(f:A->term label B):sub_term f(rename Old(@R.lit A t))=root t.
Proof. unfold R.lit,root;induction t;cbn [rename sub_term datum map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Definition gate {A:Set} t(o:term label A):=equation(node(Old R.Ready)[root t])(node(Old R.Check)[node(New Next)[o]]).
Theorem connected_rows {A:Set} ws t h (o:term label A):regular h t->words t=map stream ws++repeat Blank(2^h-length ws)->
 exists d,W.path positive table (gate t o) d d (finish (R.rows_ok ws) t(unfold_rows ws)o) /\
 d<=22*2^h+7*length(concat ws)+2.
Proof.
 intros Rg E;destruct(@R.bank_decision_chain unit ws t h (var tt) Rg E)as [d [Run Work]].
 pose proof(@W.transferred R.symbol label unit A Old (fun _=>node(New Next)[o]) R.pos positive R.tab table
   (fun _=>eq_refl) inherited _ _ _ _ Run)as First.
 change (W.path positive table (equation(node(Old R.Ready)[sub_term (fun _:unit=>node(New Next)[o])(rename Old (R.lit t))])
    (node(Old R.Check)[node(New Next)[o]])) d d (graft Old (fun _:unit=>node(New Next)[o])(R.outcome (R.rows_ok ws)t (var tt)))) in First.
 rewrite forwarded in First;assert(Out:graft Old (fun _:unit=>node(New Next)[o])(R.outcome (R.rows_ok ws)t (var tt))=
 open (R.rows_ok ws)t o).
 { destruct(R.rows_ok ws);cbn [graft R.outcome open place rename sub_graph sub_term map];now rewrite ?forwarded. }
 rewrite Out in First;destruct(continued (R.rows_ok ws) ws o Rg E)as [j [Second J]].
 exists(d+j);split;[eapply W.link;eassumption|]. pose proof(R.work_exact Rg)as Size;rewrite E,R.words_fee in Size.
 pose proof(regular_length _ _ Rg)as N;rewrite E,length_app,length_map,repeat_length in N;lia.
Qed.
Print Assumptions signature.
Print Assumptions connected_rows.
