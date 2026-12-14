From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput CompactRecords RAMLayout RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData
 RAMPortGraph RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixBackendExtent RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module X:=RadixBackendExtent. Module B:=X.B. Module T:=X.T. Module S:=X.S. Module R:=X.R. Module Rows:=X.Rows.
Module Bits:=S.Bits. Module W:=RadixBackendWire.

(** The initial cursor is the exclusive end taken from the physical
    source bank. Visiting children right to left lets the parent prepend
    its record without moving any of the records already written. *)
Inductive control:Set:=Open|Nil|Cons|Walk|Got(s:R.small)|Kids|Tail|Acc|Seal(s:R.small)|Mark(s:R.small)|Row(s:R.small)
 |Finish(tree:bool)|Close(tree:bool)|Indexed(tree:bool).
Inductive label:Set:=Old(s:X.label)|New(c:control).
Definition hd h:=Old(X.hd h).
Definition rowop s:=Old(X.Old(B.Old(T.Old(S.nrow s)))).
Definition bits s:=Old(X.Old(B.Old(T.Old(S.num s)))).
Definition core s:=Old(X.incore s).
Definition syntax s:=Old(X.syntax s).
Definition pos k:=match k with Old s=>X.pos s|New Nil|New Cons|New Acc|New(Row _)|New(Indexed _)=>true|_=>false end.
Definition aux k:=match k with Old s=>X.aux s|New Nil=>0|New Open=>1|New Acc|New Cons|New Tail|New(Finish _)|New(Indexed _)=>2
 |New(Got _)|New(Mark _)=>4|_=>3 end.
Definition word {A:Set} bs:=@datum label hd A (fun _=>node(hd E)[]) (stream bs).
Definition entry:Type:=((R.small*list bool)*list bool)%type.
Definition decoded (r:entry):=Framing.Cell(Some(S.scope_tag(fst r)))(number(snd r)).
Fixpoint rows {A:Set}(xs:list entry):RAMPortGraph.term label A:=match xs with []=>node(New Nil)[]|((id,v),e)::xs=>node(New(Row id))[word v;word e;rows xs]end.
Fixpoint stack {A:Set}(xs:list(RAMPortGraph.term label A)):=match xs with []=>node(New Nil)[]|x::xs=>node(New Cons)[x;stack xs]end.
Definition walk {A:Set}(t end_ rs o:RAMPortGraph.term label A):=equation t(node(New Walk)[end_;rs;o]).
Definition kids {A:Set}(ts end_ rs o:RAMPortGraph.term label A):=equation ts(node(New Kids)[end_;rs;o]).
Definition acc {A:Set}(end_ rs o:RAMPortGraph.term label A):=equation(node(New Acc)[end_;rs])o.
Definition table x y:option(graph label nat):=let v:=@var label nat in match x,y with
 |Old a,Old b=>option_map(place Old)(X.table a b)
 |Old(X.New(X.Sized mode)),New Open=>Some(walk(v 0)(v 2)(node(New Nil)[])(node(New(Finish mode))[v 1;v 3]))
 |Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.Old(R.Data E)))))))),New Open=>Some(equation(node(hd E)[])(v 0))
 |Old(X.Old(B.Old(T.New(T.Syntax s deg)))),New Walk=>let k:=T.width deg in
    Some(equation(v(1+k))(node(rowop Rows.Copy)[node(New(Got s))[v 0;stack(map v(rev(seq 1 k)));v(2+k);v(3+k)]]))
 |Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied))))))),New(Got s)=>
    Some(kids(v 3)(v 0)(v 4)(node(New(Seal s))[v 2;v 1;v 5]))
 |New Nil,New Kids=>Some(acc(v 0)(v 1)(v 2))
 |New Cons,New Kids=>Some(walk(v 0)(v 2)(v 3)(node(New Tail)[v 1;v 4]))
 |New Acc,New Tail=>Some(kids(v 2)(v 0)(v 1)(v 3))
 |New Acc,New(Seal s)=>Some(equation(v 0)(node(bits Bits.Dec)[node(New(Mark s))[v 2;v 3;v 1;v 4]]))
 |Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.New(Bits.Return _))))))),New(Mark s)=>Some(acc(v 0)(node(New(Row s))[v 1;v 2;v 3])(v 4))
 |New Acc,New(Finish mode)=>Some(equation(v 0)(node(core R.Drop)[node(New(Close mode))[v 1;v 2;v 3]]))
 |Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.Old R.Gone))))))),New(Close mode)=>Some(equation(node(New(Indexed mode))[v 0;v 1])(v 2))
 |_,_=>None end.
Lemma inherited x y:table(Old x)(Old y)=option_map(place Old)(X.table x y).
Proof. destruct x as [[[[[[[x|x]|x]|x]|x]|x]|x]|x];destruct x;try destruct h;reflexivity. Qed.
Definition tested p n:=match p,n with Old _,Old _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p && negb(pos n) && conserved(free_names g)(seq 0(aux p+aux n)) &&bound_ok g && graph_arity aux g &&(size g<=?9)end end.
Lemma local_rows p n:tested p n=true.
Proof.
 destruct p as[p|p],n as[n|n];try reflexivity.
 all:repeat match goal with |x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x
 |x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x|x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x
 |x:R.symbol|-_=>destruct x|x:head|-_=>destruct x|x:X.control|-_=>destruct x|x:T.control|-_=>destruct x
 |x:Rows.local|-_=>destruct x|x:Bits.op|-_=>destruct x|x:control|-_=>destruct x|x:T.degree|-_=>destruct x end;try reflexivity.
Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof.
 intros p n g Q;pose proof(local_rows p n)as H;destruct p as[p|p],n as[n|n].
 { rewrite inherited in Q;destruct(X.table p n)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   apply (embedded Old X.pos pos X.aux aux X.table 12 p n z (fun _=>eq_refl)(fun _=>eq_refl)X.signature R0). }
 all:cbn [tested] in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.
Definition escope s:=Old(X.Old(B.Old(T.Old s))).
Lemma scope_rules x y:table(escope x)(escope y)=option_map(place escope)(S.table x y).
Proof. unfold escope;rewrite inherited,X.inherited,B.inherited,T.inherited;destruct(S.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Definition erows s:=escope(S.erows s).
Lemma erules x y:table(erows x)(erows y)=option_map(place erows)(Rows.table x y).
Proof. unfold erows;rewrite scope_rules,S.row_rules;destruct(Rows.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma source_scope {A D:Set} bs (f:A->RAMPortGraph.term label D):sub_term f(rename escope(@S.bitword A bs))=word bs.
Proof. unfold S.bitword,word;induction bs;cbn [stream datum rename sub_term map];rewrite ?IHbs;reflexivity. Qed.
Lemma source_row {A D:Set} bs (f:A->RAMPortGraph.term label D):sub_term f(rename erows(@Rows.root A(stream bs)))=word bs.
Proof. unfold Rows.root,word;induction bs;cbn [stream datum rename sub_term map];rewrite ?IHbs;reflexivity. Qed.
Lemma copy_end {A:Set} bs(o:RAMPortGraph.term label A):W.path pos table(equation(word bs)(node(rowop Rows.Copy)[o]))(1+2*length bs)(1+2*length bs)
 (equation(node(rowop Rows.Copied)[word bs;word bs])o).
Proof. pose proof(@Rows.copy_word unit bs(var tt))as P;
 pose proof(@W.transferred _ _ _ _ erows(fun _:unit=>o)Rows.positive pos Rows.table table(fun _=>eq_refl)erules _ _ _ _ P)as Run.
 cbn[Rows.copied graft place rename sub_graph sub_term map]in Run;now rewrite !source_row in Run. Qed.
Lemma decrement {A:Set} bs(o:RAMPortGraph.term label A):exists d,W.path pos table(equation(word bs)(node(bits Bits.Dec)[o]))d d
 (equation(node(bits(Bits.Return true))[word(Bits.decrement bs)])o)/\d<=2*length bs+1.
Proof. destruct(@S.decrement_word unit bs(var tt))as[d[P C]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ escope(fun _:unit=>o)S.pos pos S.table table(fun _=>eq_refl)scope_rules _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !source_scope in Run. Qed.
Lemma erase {A:Set} bs(o:RAMPortGraph.term label A):W.path pos table(equation(word bs)(node(core R.Drop)[o]))(1+length bs)(1+length bs)
 (equation(node(core R.Gone)[])o).
Proof. pose proof(@S.erase_word unit bs(var tt))as P;
 pose proof(@W.transferred _ _ _ _ escope(fun _:unit=>o)S.pos pos S.table table(fun _=>eq_refl)scope_rules _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite source_scope in Run. Qed.
Lemma lifted_word {A:Set} bs:rename syntax (@T.word A bs)=word bs.
Proof. unfold T.word,T.source,word;induction bs;cbn [stream datum rename map];rewrite ?IHbs;reflexivity. Qed.
Lemma enter {A:Set} s v deg ts bs rs(o:RAMPortGraph.term label A):length ts=T.width deg->W.path pos table
 (walk(rename syntax(T.make s v deg ts))(word bs)(rows rs)o)(1+((1+2*length bs)+1))(1+((1+2*length bs)+1))
 (kids(stack(map(rename syntax)(rev ts)))(word bs)(rows rs)(node(New(Seal s))[word v;word bs;o])).
Proof.
 intro L;set(kont:=node(New(Got s))[word v;stack(map(rename syntax)(rev ts));rows rs;o]).
 eapply W.link with(h:=equation(word bs)(node(rowop Rows.Copy)[kont]));[|eapply W.link;[apply copy_end|apply W.one,W.firing;reflexivity]].
 apply W.one,W.firing;unfold kont;destruct deg;cbn [T.width]in L;
 repeat match type of L with context[length ?z]=>is_var z;destruct z;cbn[length]in L;try discriminate end;
 unfold walk,T.make;cbn [rename map];rewrite lifted_word;reflexivity.
Qed.
Lemma seal {A:Set} s v e bs rs(o:RAMPortGraph.term label A):exists d,
 W.path pos table(acc(word bs)(rows rs)(node(New(Seal s))[word v;word e;o]))d d(acc(word(Bits.decrement bs))(rows(((s,v),e)::rs))o)/\d<=2*length bs+3.
Proof. destruct(@decrement A bs(node(New(Mark s))[word v;word e;rows rs;o]))as[d[Run C]];
 exists(1+(d+1));split;[eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Run|apply W.one,W.firing;reflexivity]|lia]. Qed.
From PTSrk.ExplicitPTS Require RAMPlacement.
Definition total xs:=fold_right(fun x n=>CompactRecords.nodes x+n)0 xs.
Fixpoint paint p xs suffix:=match xs with []=>suffix|x::ys=>paint p ys(RAMLayout.emit(p+total ys)x suffix)end.
Lemma node_total x:CompactRecords.nodes x=S(total(rev(RAMPlacement.children_of x))).
Proof. destruct x;cbn [total RAMPlacement.children_of CompactRecords.nodes rev List.app fold_right];lia. Qed.
Lemma paint_node p x tl:RAMLayout.emit p x tl=Framing.Cell(Some(RAMLayout.top x))(p+CompactRecords.nodes x)::paint(S p)(rev(RAMPlacement.children_of x))tl.
Proof. destruct x;cbn[RAMLayout.top RAMLayout.emit RAMPlacement.children_of paint total fold_right rev List.app];rewrite ?Nat.add_0_r;
  repeat first[reflexivity|lia|f_equal]. Qed.
Definition compute {A:Set}(pt:RAMPortGraph.term T.label A)x:=forall p bs rs(o:RAMPortGraph.term label A),number bs=p+CompactRecords.nodes x->
 exists final rs' d,W.path pos table(walk(rename syntax pt)(word bs)(rows rs)o)d d(acc(word final)(rows rs')o)/\
 number final=p /\length final=length bs /\map decoded rs'=RAMLayout.emit p x(map decoded rs) /\ d<=CompactRecords.nodes x*(4*length bs+20).
Definition uniform w (r:entry):=length(snd(fst r))=w /\length(snd r)=w.
Definition compute_width {A:Set}(pt:RAMPortGraph.term T.label A)x:=forall p bs rs(o:RAMPortGraph.term label A),number bs=p+CompactRecords.nodes x->
 exists final rs' d,W.path pos table(walk(rename syntax pt)(word bs)(rows rs)o)d d(acc(word final)(rows rs')o)/\
 number final=p /\length final=length bs /\map decoded rs'=RAMLayout.emit p x(map decoded rs) /\
 (T.width_ok (length bs) pt->Forall(uniform(length bs))rs->Forall(uniform(length bs))rs') /\d<=CompactRecords.nodes x*(4*length bs+20).
Lemma forest_width {A:Set} ts xs:Forall2 (@compute_width A) ts xs->forall p bs rs(o:RAMPortGraph.term label A),number bs=p+total xs->
 exists final rs' d,W.path pos table(kids(stack(map(rename syntax)ts))(word bs)(rows rs)o)d d(acc(word final)(rows rs')o)/\
 number final=p /\length final=length bs /\map decoded rs'=paint p xs(map decoded rs)/\(Forall(T.width_ok(length bs))ts->Forall(uniform(length bs))rs->Forall(uniform(length bs))rs')/\d<=total xs*(4*length bs+20)+2*length xs+1.
Proof.
 induction 1 as[|pt x ts xs Head Rest IH];intros p bs rs o Num.
 - exists bs,rs,1;split;[apply W.one,W.firing;reflexivity|];unfold total in *;cbn[paint fold_right length]in *;repeat split;auto;lia.
 - cbn [total fold_right]in Num;fold(total xs)in Num.
   destruct(Head(p+total xs)bs rs (node(New Tail)[stack(map(rename syntax)ts);o])ltac:(lia))as[b1[r1[d1[P[N1[L1[Out[B1 C1]]]]]]]].
   destruct(IH p b1 r1 o N1)as[b2[r2[d2[Q[N2[L2[V[B2 C2]]]]]]]].
   exists b2,r2,(1+(d1+(1+d2)));split.
   + eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact P|];eapply W.link;[apply W.one,W.firing;reflexivity|exact Q].
   + split;[exact N2|split;[congruence|split;[cbn[paint];congruence|split]]].
     { intros Well Suf;inversion Well;subst;rewrite L1 in B2;apply B2;[assumption|apply B1;assumption]. }
     rewrite L1 in C2;cbn [total fold_right length];fold(total xs);nia.
Qed.
Lemma vertex_width {A:Set} s v deg ts x:S.scope_tag(s,v)=RAMLayout.top x->
 length ts=T.width deg ->length(RAMPlacement.children_of x)<=4->Forall2 (@compute_width A) (rev ts)(rev(RAMPlacement.children_of x))->compute_width(T.make s v deg ts)x.
Proof.
 intros Tag Len Fan Children p bs rs o Num;set(kids0:=rev(RAMPlacement.children_of x))in *;pose proof(node_total x)as N;fold kids0 in N.
 destruct(@forest_width A _ _ Children (S p)bs rs (node(New(Seal s))[word v;word bs;o])ltac:(lia))as[b1[r1[d1[Run[N1[L1[Out[B1 C1]]]]]]]].
 destruct(@seal A s v bs b1 r1 o)as[d2[Close C2]].
 exists(Bits.decrement b1),(((s,v),bs)::r1),((1+((1+2*length bs)+1))+(d1+d2));split.
 - eapply W.link;[apply enter,Len|];eapply W.link;[exact Run|exact Close].
 - rewrite Bits.dec_length,Bits.dec_value by lia;split;[lia|split;[exact L1|split]].
   + rewrite paint_node;change(Framing.Cell(Some(S.scope_tag(s,v)))(number bs)::map decoded r1=Framing.Cell(Some(top x))(p+CompactRecords.nodes x)::paint(S p)kids0(map decoded rs));rewrite Tag,Num,Out;reflexivity.
   + split.
     * intros Well Suf;apply T.width_make in Well as[L Kids];constructor;[split;auto|apply B1;[now apply Forall_rev|exact Suf]].
     * assert(length kids0<=4)by(unfold kids0;now rewrite length_rev);rewrite L1 in C2;nia.
Qed.
Theorem emit_tree_width {A:Set} pt x:T.represents pt x->@compute_width A pt x.
Proof. induction 1;eapply vertex_width;try reflexivity;try solve[cbn[RAMPlacement.children_of length];lia];cbn[RAMPlacement.children_of rev List.app];repeat constructor;assumption. Qed.
Corollary emit_tree {A:Set} pt x:T.represents pt x->@compute A pt x.
Proof. intros Rep p bs rs o Num;destruct(@emit_tree_width A pt x Rep p bs rs o Num)as[b[z[d[P[N[L[E[_ C]]]]]]]];exists b,z,d;auto. Qed.
From PTSrk.ExplicitPTS Require RAMCode RAMScope TreeEncoding.
Lemma count_rows mode xs x n:B.extracted mode xs x n->CompactRecords.nodes x=length xs.
Proof.
 destruct mode;cbn [B.extracted];intros[z[Z[-> _]]].
 - apply RAMScope.decode_exact in Z as[_ Tags];pose proof(f_equal (@length(option tag))Tags)as L;
   rewrite <-TreeEncoding.claim_is_local,length_map,spelled_length in L;rewrite TreeEncoding.scratch_size;cbn[length]in L;lia.
 - pose proof(CompactRecords.parse_spells _ _ Z)as Tags;pose proof(f_equal (@length(option tag))Tags)as L;
   rewrite length_map,spelled_length in L;cbn[length]in L;lia.
Qed.
Fixpoint marks {A:Set} n:RAMPortGraph.term label A:=match n with 0=>node(Old(X.Old(B.New B.Base)))[]|S n=>node(Old(X.Old(B.New B.Tick)))[marks n]end.
Lemma marks_sub {A D:Set} n(f:A->RAMPortGraph.term label D):sub_term f(rename Old(@X.marks A n))=marks n.
Proof. induction n;cbn[X.marks marks rename sub_term map];rewrite ?IHn;reflexivity. Qed.
Lemma seed_sub {A D:Set} bs(f:A->RAMPortGraph.term label D):sub_term f(rename Old(@X.source A(stream bs)))=word bs.
Proof. unfold X.source,word;induction bs;cbn [stream datum rename sub_term map];rewrite ?IHbs;reflexivity. Qed.
Definition bank {A:Set} tree t(o:RAMPortGraph.term label A):=graft Old(fun _:unit=>node(New Open)[o])(@X.bank unit tree t(var tt)).
Definition completed {A:Set} tree rs n(o:RAMPortGraph.term label A):=equation(node(New(Indexed tree))[rows rs;marks n])o.
Definition outcome {A:Set} tree ws (o:RAMPortGraph.term label A)g:=if S.accepted tree ws then exists x rs n,
 B.extracted tree(records(map number ws))x n /\map decoded rs=RAMLayout.emit 0 x[] /\g=completed tree rs n o
 else g=equation(node(hd E)[])o.
Definition width_outcome {A:Set} w tree ws(o:RAMPortGraph.term label A)g:=if S.accepted tree ws then exists x rs n,
 B.extracted tree(records(map number ws))x n /\map decoded rs=RAMLayout.emit 0 x[] /\Forall(uniform w)rs /\g=completed tree rs n o
 else g=equation(node(hd E)[])o.
Theorem connected_index_width {A:Set} tree w ws t(o:RAMPortGraph.term label A):let q:=length ws in let h:=Nat.log2_up q in
 q<2^w->Forall(fun x:list bool=>length x=w)ws->regular h t->words t=map stream ws++repeat Blank(2^h-q)->
 exists g d,W.path pos table(bank tree t o)d d g /\width_outcome w tree ws o g/\d<=745*(q+1)*(w+1).
Proof.
 intros q h Q Width Rg E;destruct(@X.connected_extent_width unit tree w ws t (var tt) Q Width Rg E)as[g[d[P[Good Charge]]]].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>node(New Open)[o])X.pos pos X.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Seed.
 fold(bank tree t o)in Seed;fold q in Charge;unfold X.width_outcome in Good;unfold width_outcome;destruct(S.accepted tree ws)eqn:OK.
 - destruct Good as[x[p[n[bs[Read[Rep[Bound[At[Val ->]]]]]]]]];cbn [X.sized graft place rename sub_graph sub_term map] in Seed;
   rewrite seed_sub,marks_sub,rename_twice in Seed;fold syntax in Seed;rewrite (@X.ground_syntax _ _ _ syntax x p Rep)in Seed.
   assert(P':T.represents (@B.replace_tree unit A p)x)by(exact(proj1(@B.sub_syntax unit A x p Rep (fun _=>node(B.hd NetWords.E)[])))).
   assert(L:length bs=w)by(eapply Forall_forall in Width;[exact Width|eapply nth_error_In,At]).
   destruct(@emit_tree_width A _ _ P' 0 bs [] (node(New(Finish tree))[marks n;o]) Val)as[final[rs[a[Run[Num[Len[Rows0[Sz Cost]]]]]]]].
   assert(All:Forall(uniform w)rs)by(rewrite L in Sz;apply Sz;[exact(@B.replace_width unit A x p Rep w Bound)|constructor]).
   exists(completed tree rs n o),(d+(1+(a+(1+((1+length final)+1)))));split.
   + eapply W.link;[exact Seed|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Run|].
     eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|apply W.one,W.firing;reflexivity].
   + split;[exists x,rs,n;auto|];pose proof(@count_rows tree _ x n Read)as N;pose proof(B.word_bound ws)as Bnd;fold q in Bnd;
     clear -Charge Len L Cost N Bnd;nia.
 - subst g;cbn [graft place rename sub_graph sub_term map]in Seed;exists(equation(node(hd NetWords.E)[])o),(d+1);split;
   [eapply W.link;[exact Seed|apply W.one,W.firing;reflexivity]|split;[reflexivity|nia]].
Qed.
Theorem connected_index {A:Set} tree w ws t(o:RAMPortGraph.term label A):let q:=length ws in let h:=Nat.log2_up q in
 q<2^w->Forall(fun x:list bool=>length x=w)ws->regular h t->words t=map stream ws++repeat Blank(2^h-q)->
 exists g d,W.path pos table(bank tree t o)d d g /\outcome tree ws o g/\d<=745*(q+1)*(w+1).
Proof. intros q h Q Width Rg E;destruct(@connected_index_width A tree w ws t o Q Width Rg E)as[g[d[P[R C]]]];exists g,d;split;[exact P|split;[|exact C]].
 unfold width_outcome in R;unfold outcome;destruct(S.accepted tree ws);[destruct R as[x[rs[n[U[V[_ G]]]]]];exists x,rs,n;auto|exact R]. Qed.
Definition controls:=[Open;Nil;Cons;Walk;Kids;Tail;Acc;Finish false;Finish true;Close false;Close true;Indexed false;Indexed true]++
 flat_map(fun s=>[Got s;Seal s;Mark s;Row s])R.smalls.
Definition labels:=map Old X.labels++map New controls.
Theorem finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,X.finite_signature|right;apply in_map];unfold controls;apply in_or_app;destruct c;
 try solve[left;try destruct tree;cbn;tauto]. all:right;apply in_flat_map;exists s;split;[apply R.all_small|cbn;tauto]. Qed.
Print Assumptions emit_tree.
Print Assumptions connected_index.
Print Assumptions signature.
Print Assumptions finite_signature.
Print Assumptions connected_index_width.
