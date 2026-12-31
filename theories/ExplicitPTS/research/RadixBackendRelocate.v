From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMCode TreeEncoding TreeSpine CompactMachine CompactRecords
 NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion
 PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixBackendRecord RadixBackendScope RadixBackendSyntax RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module R:=RadixBackendRecord.
Module S:=RadixBackendScope.
Module T:=RadixBackendSyntax.
Module W:=RadixBackendWire.

(** The left-nested context is consumed from its newest entry. Its
    stored domains become the right-nested product spine. No domain,
    certificate body, or target is copied. The marks locate the body
    and each extra rank demand in the resulting file-shaped tree. *)
Definition tag_id t:=let n:=RAMFrameLanes.opcode t in R.Small(Nat.testbit n 0)(Nat.testbit n 1)(Nat.testbit n 2)
 (Nat.testbit n 3)(Nat.testbit n 4)(Nat.testbit n 5)false.
Lemma retyped t a: t=ePi \/ t=Framing.entry \/ t=emptyFile ->S.scope_tag(tag_id t,a)=t.
Proof. intros [A|[A|A]];subst t;unfold S.scope_tag;cbn [fst snd];
 change (match (if number a=?0 then Some ePi else None) with Some x=>x|_=>ePi end=ePi) ||
 change (match (if number a=?0 then Some Framing.entry else None) with Some x=>x|_=>Framing.entry end=Framing.entry) ||
 change (match (if number a=?0 then Some emptyFile else None) with Some x=>x|_=>emptyFile end=emptyFile);
 destruct(number a=?0);reflexivity. Qed.
Inductive control:Set:=Open(tree:bool)|Claim|Roll|Wrap|Done|Base|Tick|Ready(tree:bool).
Inductive label:Set:=Old(s:T.label)|New(c:control).
Definition hd h:=Old(T.hd h).
Definition op s d:=Old(T.New(T.Syntax s d)).
Definition pos k:=match k with Old s=>T.pos s|New Done|New Base|New Tick|New(Ready _)=>true|_=>false end.
Definition aux k:=match k with Old s=>T.aux s|New Base=>0|New Tick|New(Open _)=>1|New Claim=>2|New Wrap=>4|_=>3 end.
Definition source {A:Set} t:=@datum label hd A (fun _=>node(hd E)[])t.
Fixpoint marks {A:Set} n:RAMPortGraph.term label A:=match n with 0=>node(New Base)[]|S n=>node(New Tick)[marks n]end.
Definition drive {A:Set}(ctx body height o:RAMPortGraph.term label A):=equation ctx(node(New Roll)[body;height;o]).
Definition done {A:Set}(empty body height o:RAMPortGraph.term label A):=equation(node(New Done)[empty;body;height])o.
Definition ready {A:Set} mode(syntax height bank o:RAMPortGraph.term label A):=equation(node(New(Ready mode))[syntax;height;bank])o.
Definition table x y:option(graph label nat):=let v:=@var label nat in match x,y with
 |Old a,Old b=>option_map(place Old)(T.table a b)
 |Old(T.New T.Parsed),New(Open true)=>Some(equation(v 0)(node(New Claim)[v 1;v 2]))
 |Old(T.New T.Parsed),New(Open false)=>Some(ready false(v 0)(node(New Base)[])(v 1)(v 2))
 |Old(T.Old(S.Old(S.F.Old(S.Bits.Old(S.Rows.Old(R.Data E)))))),New(Open _)=>Some(equation(node(hd E)[])(v 0))
 |Old(T.New(T.Syntax _ T.Three)),New Claim=>Some(drive(v 1)(v 2)(node(New Base)[])(node(New Wrap)[v 0;v 3;v 4;v 5]))
 |Old(T.New(T.Syntax _ T.Two)),New Roll=>Some(drive(v 1)(node(op(tag_id ePi)T.Two)[v 0;v 2;v 3])(node(New Tick)[v 4])(v 5))
 |Old(T.New(T.Syntax _ T.Zero)),New Roll=>Some(done(node(op(tag_id emptyFile)T.Zero)[v 0])(v 1)(v 2)(v 3))
 |New Done,New Wrap=>Some(ready true(node(op(tag_id Framing.entry)T.Three)[v 3;v 0;v 1;v 4])(v 2)(v 5)(v 6))
 |_,_=>None end.
Lemma inherited x y:table(Old x)(Old y)=option_map(place Old)(T.table x y).
Proof. destruct x as [[[[[x|x]|x]|x]|x]|x];destruct x;try destruct h;try destruct d;reflexivity. Qed.
Definition tested p n:=match p,n with Old _,Old _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p && negb(pos n) && conserved(free_names g)(seq 0(aux p+aux n)) &&bound_ok g && graph_arity aux g &&(size g<=?8)end end.
Lemma local_rows p n:tested p n=true.
Proof.
 destruct p as[p|p],n as[n|n];try reflexivity.
 all:repeat match goal with |x:T.label|-_=>destruct x|x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x
 |x:S.Bits.label|-_=>destruct x|x:S.Rows.label|-_=>destruct x|x:R.symbol|-_=>destruct x|x:head|-_=>destruct x
 |x:T.control|-_=>destruct x|x:T.degree|-_=>destruct x|x:S.control|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity.
 all:repeat match goal with b:bool|-_=>destruct b end;reflexivity.
Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof.
 intros p n g Q;pose proof(local_rows p n)as H;destruct p as[p|p],n as[n|n].
 { rewrite inherited in Q;destruct(T.table p n)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   apply (embedded Old T.pos pos T.aux aux T.table 12 p n z (fun _=>eq_refl)(fun _=>eq_refl)T.signature R0). }
 all:cbn [tested] in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as [[[[[P N] F0] B] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.
Lemma context_walk_width {A:Set} ds(pt:RAMPortGraph.term T.label A):T.represents pt(original_context ds)->
 forall body bodycode (n:nat)(o:RAMPortGraph.term label A),T.represents body (proof_node bodycode)->
 exists temp zp d,T.represents temp (proof_node(nest(TreeEncoding.forward ds)bodycode)) /\T.represents zp(CompactRecords.library_node empty_lib) /\
 (forall w,T.width_ok w pt->T.width_ok w body->T.width_ok w temp /\T.width_ok w zp) /\
 W.path pos table(drive(rename Old pt)(rename Old body)(marks n)o)d d(done(rename Old zp)(rename Old temp)(marks(length(TreeEncoding.forward ds)+n))o)/\d=S(length(TreeEncoding.forward ds)).
Proof.
 revert pt;induction ds as[|ds IH decl];intros pt P body bc n o B;cbn [original_context]in P.
 - inversion P;subst;exists body,(T.make(tag_id emptyFile)v T.Zero[]),1;cbn [TreeEncoding.forward nest length Nat.add].
   split;[exact B|split;[cbn[library_node];rewrite <-(@retyped emptyFile v ltac:(tauto)) at 2;constructor|split;[|split;[apply W.one,W.firing;reflexivity|reflexivity]]]]. intros w C V;apply T.width_make in C as[K _];split;[exact V|apply T.width_make;split;auto].
 - inversion P;subst. set(p:=T.make(tag_id ePi)v T.Two[b;body]).
   assert(PB:T.represents p(proof_node(product_code decl bc))).
   { unfold p;cbn [proof_node];rewrite <-(@retyped ePi v ltac:(tauto)) at 2;constructor;assumption. }
   destruct(IH _ ltac:(eassumption) p (product_code decl bc)(S n)o PB)as[u[z[d[U[Z[Sizes[Run C]]]]]]].
   exists u,z,(1+d);cbn [TreeEncoding.forward];rewrite length_app;cbn [length];rewrite TreeScopeInput.nest_append;cbn [nest].
   split;[exact U|split;[exact Z|split]].
   { intros w Ctx Act;apply T.width_make in Ctx as[L Kids];inversion Kids;subst;repeat match goal with H:Forall _ (_::_)|-_=>inversion H;subst;clear H end;apply Sizes;[assumption|unfold p;apply T.width_make;split;[reflexivity|repeat constructor;assumption]]. }
   split;[|lia].
   replace (length(TreeEncoding.forward ds)+1+n)with(length(TreeEncoding.forward ds)+S n)by lia.
   eapply W.link;[apply W.one,W.firing;reflexivity|exact Run].
Qed.
Lemma context_walk {A:Set} ds(pt:RAMPortGraph.term T.label A):T.represents pt(original_context ds)->
 forall body bodycode (n:nat)(o:RAMPortGraph.term label A),T.represents body (proof_node bodycode)->
 exists temp zp d,T.represents temp (proof_node(nest(TreeEncoding.forward ds)bodycode)) /\T.represents zp(CompactRecords.library_node empty_lib) /\
 W.path pos table(drive(rename Old pt)(rename Old body)(marks n)o)d d(done(rename Old zp)(rename Old temp)(marks(length(TreeEncoding.forward ds)+n))o)/\d=S(length(TreeEncoding.forward ds)).
Proof. intros C body bc n o P;destruct(@context_walk_width A ds pt C body bc n o P)as[u[z[d[U[Z[_[Run K]]]]]]];exists u,z,d;auto. Qed.
Lemma claim_walk_width {A:Set} q(pt:RAMPortGraph.term T.label A):T.represents pt(original q)->forall bank o,
 exists tree d,T.represents tree(TreeEncoding.scratch q)/\(forall w,T.width_ok w pt->T.width_ok w tree)/\W.path pos table
 (equation(node(Old(T.New T.Parsed))[rename Old pt;bank])(node(New(Open true))[o]))d d
 (ready true(rename Old tree)(marks(length(TreeEncoding.forward(RAMCode.declarations q))))bank o)/\d=4+length(TreeEncoding.forward(RAMCode.declarations q)).
Proof.
 intros Shape bank output;unfold original in Shape;inversion Shape;subst.
 set(wrap:=node(New Wrap)[rename Old(T.word v);rename Old c;bank;output]).
 destruct(@context_walk_width A (RAMCode.declarations q) a ltac:(eassumption) b (RAMCode.proof q) 0 wrap ltac:(eassumption))as[temp[z[d[U[Z[Bound[Run Count]]]]]]].
 rewrite Nat.add_0_r in Run;exists(T.make(tag_id Framing.entry)v T.Three[z;temp;c]),(1+(1+(d+1))).
 split;[unfold TreeEncoding.scratch;cbn [library_node];rewrite <-(@retyped Framing.entry v ltac:(tauto))at 2;constructor;assumption|split].
 { intros w Q;apply T.width_make in Q as[L Kids];repeat match goal with H:Forall _ (_::_)|-_=>inversion H;subst;clear H end;
   destruct(Bound _ ltac:(eassumption) ltac:(eassumption))as[X Y];apply T.width_make;split;[reflexivity|repeat constructor;assumption]. }
 split;[|lia].
 do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[exact Run|apply W.one,W.firing;reflexivity].
Qed.
Lemma claim_walk {A:Set} q(pt:RAMPortGraph.term T.label A):T.represents pt(original q)->forall bank o,
 exists tree d,T.represents tree(TreeEncoding.scratch q)/\W.path pos table
 (equation(node(Old(T.New T.Parsed))[rename Old pt;bank])(node(New(Open true))[o]))d d
 (ready true(rename Old tree)(marks(length(TreeEncoding.forward(RAMCode.declarations q))))bank o)/\d=4+length(TreeEncoding.forward(RAMCode.declarations q)).
Proof. intros C b o;destruct(@claim_walk_width A q pt C b o)as[t[d[P[_[Run K]]]]];exists t,d;auto. Qed.
Lemma rehome_source {A B:Set} t(f:A->RAMPortGraph.term label B):sub_term f(rename Old(@T.source A t))=source t.
Proof. unfold T.source,source;induction t;cbn [datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma renamed_source {A:Set} t:rename Old(@T.source A t)=source t.
Proof. unfold T.source,source;induction t;cbn [datum rename map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Definition replace_tree {A B:Set}(t:RAMPortGraph.term T.label A):RAMPortGraph.term T.label B:=sub_term(fun _:A=>node(T.hd E)[])t.
Lemma replace_source {A B:Set} t:@replace_tree A B (@T.source A t)=@T.source B t.
Proof. unfold replace_tree,T.source;induction t;cbn [datum sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma sub_syntax {A B:Set} x t:T.represents t x->forall f:A->RAMPortGraph.term label B,
 T.represents(@replace_tree A B t)x /\sub_term f(rename Old t)=rename Old(replace_tree t).
Proof.
 induction 1;intro f;repeat match goal with H:forall _ : _->RAMPortGraph.term label _,_|-_=>specialize(H f);destruct H end;
 unfold T.make,replace_tree;cbn [rename sub_term map];unfold T.word;
 change (sub_term(fun _:A=>node(T.hd E)[])(@T.source A(stream v)))with(@replace_tree A B (@T.source A(stream v)));
 rewrite replace_source;split.
 all:try solve[constructor;assumption].
 all:rewrite rehome_source,renamed_source;repeat f_equal;try assumption.
Qed.
Lemma replace_width {A B:Set} x(t:RAMPortGraph.term T.label A):T.represents t x->forall w,T.width_ok w t->T.width_ok w(@replace_tree A B t).
Proof. induction 1;intros w P;apply T.width_make in P as[Len Kids];repeat match goal with H:Forall _ (_::_)|-_=>inversion H;subst;clear H end;
 unfold T.make,replace_tree;cbn[sub_term map];unfold T.word;
 change (sub_term(fun _:A=>node(T.hd E)[])(@T.source A(stream v)))with(@replace_tree A B (@T.source A(stream v)));
 rewrite replace_source;apply T.width_make. all:split;[auto|]. all:repeat apply Forall_cons;try apply Forall_nil;auto. Qed.
From PTSrk.ExplicitPTS Require Import RecordCodec.
From PTSrk.ExplicitPTS Require RAMScope RAMEraseStorage RAMFileLayout.
Definition extracted tree xs x n:=if tree:bool then exists q,RAMScope.decode xs=Some q /\x=TreeEncoding.scratch(local_claim q)/\n=length(TreeEncoding.forward(RAMCode.declarations(local_claim q)))
 else exists f,CompactRecords.parse xs=Some f /\x=library_node f /\n=0.
Lemma context_under ds:length(TreeEncoding.forward ds)<=CompactRecords.nodes(original_context ds).
Proof. induction ds;cbn [TreeEncoding.forward original_context CompactRecords.nodes length];rewrite ?length_app;cbn [length];lia. Qed.
Lemma word_bound ws:length(records(map number ws))<=length ws.
Proof. unfold records;rewrite length_map,length_seq,length_map;pose proof(Nat.div_mod (length ws) 4 ltac:(lia));lia. Qed.
Definition bank {A:Set} tree t(o:RAMPortGraph.term label A):=graft Old(fun _:unit=>node(New(Open tree))[o])(@T.bank unit tree t(var tt)).
Definition outcome {A:Set} tree ws t(o:RAMPortGraph.term label A)g:=if S.accepted tree ws then exists x (pt:RAMPortGraph.term T.label A) n,
 extracted tree (records(map number ws))x n /\ T.represents pt x /\g=ready tree(rename Old pt)(marks n)(source t)o else g=equation(node(hd E)[])o.
Definition width_outcome {A:Set} w tree ws t(o:RAMPortGraph.term label A)g:=if S.accepted tree ws then exists x (pt:RAMPortGraph.term T.label A)n,
 extracted tree (records(map number ws))x n /\T.represents pt x /\T.width_ok w pt /\g=ready tree(rename Old pt)(marks n)(source t)o else g=equation(node(hd E)[])o.
Theorem connected_relocation_width {A:Set} tree w ws t(o:RAMPortGraph.term label A):let q:=length ws in let h:=Nat.log2_up q in
 q<2^w->Forall(fun x:list bool=>length x=w)ws->regular h t->words t=map stream ws++repeat Blank(2^h-q)->
 exists g d,W.path pos table(bank tree t o)d d g /\width_outcome w tree ws t o g/\d<=667*(q+1)*(w+1).
Proof.
 intros q h Q Width Rg E;destruct(@T.connected_syntax_width unit tree w ws t (var tt) Q Width Rg E)as[g[d[P[Good Charge]]]].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>node(New(Open tree))[o])T.pos pos T.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Parse.
 fold(bank tree t o)in Parse;fold q in Charge;unfold T.width_outcome in Good;unfold width_outcome;destruct(S.accepted tree ws)eqn:OK.
 - destruct Good as[x[p[Rec[Rep[Bound ->]]]]];cbn [T.success graft place rename sub_graph sub_term map] in Parse;rewrite rehome_source in Parse.
   destruct(@sub_syntax unit A x p Rep (fun _:unit=>node(New(Open tree))[o]))as[Shape Move];rewrite Move in Parse.
   assert(Safe:T.width_ok w(@replace_tree unit A p))by(exact(@replace_width unit A x p Rep w Bound)).
   set(xs:=records(map number ws))in *;destruct tree.
   + apply S.tree_scope_exact in OK as[_[cl Repr]];fold xs in Repr;pose proof(proj2 Repr)as Tags.
     pose proof(proj2(RAMScope.decode_exact xs cl) Repr)as Decode.
     rewrite (recover_complete _ _ (RAMScope.claim_arity cl) Tags)in Rec;injection Rec as X;subst x.
     rewrite <-claim_is_local in Shape;destruct(@claim_walk_width A _ _ Shape (source t) o)as[pt[a[Z[Sized[Run Count]]]]].
     exists(ready true(rename Old pt)(marks(length(TreeEncoding.forward(RAMCode.declarations(local_claim cl)))))(source t)o),(d+a).
     split;[eapply W.link;eassumption|split;[exists(TreeEncoding.scratch(local_claim cl)),pt,(length(TreeEncoding.forward(RAMCode.declarations(local_claim cl))));split;[exists cl;auto|split;[exact Z|split;[apply Sized,Safe|reflexivity]]]|]].
     pose proof(context_under(RAMCode.declarations(local_claim cl)))as Under;pose proof(f_equal (@length(option tag)) Tags)as N.
     rewrite <-claim_is_local,length_map,spelled_length in N;unfold original in N;cbn [CompactRecords.nodes length]in N.
     pose proof(word_bound ws)as Size;fold xs q in Size;clear -Under Size N Charge Count;nia.
   + apply S.file_scope_exact in OK as[_[f[Repr Scoped]]];fold xs in Repr;pose proof(proj2 Repr)as Tags.
     rewrite (recover_complete _ _ (RAMEraseStorage.shape_arity _(proj2(RAMFileLayout.file_form f)))Tags)in Rec;injection Rec as X;subst x.
     assert(Pr:CompactRecords.parse xs=Some f)by(unfold CompactRecords.parse;rewrite Tags,(read_library _ Scoped);reflexivity).
     exists(ready false(rename Old(replace_tree p))(marks 0)(source t)o),(d+1).
     split;[eapply W.link;[exact Parse|apply W.one,W.firing;reflexivity]|split;[exists(library_node f),(replace_tree p),0;split;[exists f;auto|auto]|nia]].
 - subst g;cbn [graft place rename sub_graph sub_term map]in Parse;exists(equation(node(hd NetWords.E)[])o),(d+1);split;
   [eapply W.link;[exact Parse|apply W.one,W.firing;reflexivity]|split;[reflexivity|nia]].
Qed.
Theorem connected_relocation {A:Set} tree w ws t(o:RAMPortGraph.term label A):let q:=length ws in let h:=Nat.log2_up q in
 q<2^w->Forall(fun x:list bool=>length x=w)ws->regular h t->words t=map stream ws++repeat Blank(2^h-q)->
 exists g d,W.path pos table(bank tree t o)d d g /\outcome tree ws t o g/\d<=667*(q+1)*(w+1).
Proof. intros q h Q Width Rg E;destruct(@connected_relocation_width A tree w ws t o Q Width Rg E)as[g[d[P[R C]]]];exists g,d;split;[exact P|split;[|exact C]].
 unfold width_outcome in R;unfold outcome;destruct(S.accepted tree ws);[destruct R as[x[pt[n[U[V[_ G]]]]]];exists x,pt,n;auto|exact R]. Qed.
Definition controls:=[Open true;Open false;Claim;Roll;Wrap;Done;Base;Tick;Ready true;Ready false].
Definition labels:=map Old T.labels++map New controls.
Theorem finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,T.finite_signature|right;apply in_map];destruct c;try destruct tree;cbn;tauto. Qed.
Print Assumptions context_walk.
Print Assumptions claim_walk.
Print Assumptions connected_relocation.
Print Assumptions signature.
Print Assumptions finite_signature.
Print Assumptions connected_relocation_width.
