From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits PRAMPortData RAMPortGraph RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest RadixOperandPorts.
From PTSrk.ExplicitPTS.research Require RadixBackendRelocate RadixBackendWire RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module B:=RadixBackendRelocate.
Module P:=RadixOperandPorts.
Module W:=RadixBackendWire.
Inductive label:Set:=Old(k:B.label)|Op(c:P.cmd).
Definition from s:=match s with Syn s d=>Old(B.op s d)|End=>Old(B.hd E)|Bit b=>Old(B.hd(NetWords.Digit b))|C c=>Op c end.
Definition syntax s:=Old(B.Old s).
Definition positive s:=match s with Old x=>B.pos x|Op c=>P.pos(C c)end.
Definition arity s:=match s with Old x=>B.aux x|Op c=>P.aux(C c)end.
Definition view s:=match s with
 |Old(B.Old(T.New(T.Syntax k d)))=>Some(Syn k d)
 |Old(B.Old(T.Old(S.Old(S.F.Old(S.Bits.Old(S.Rows.Old(R.Data E)))))))=>Some End
 |Old(B.Old(T.Old(S.Old(S.F.Old(S.Bits.Old(S.Rows.Old(R.Data(NetWords.Digit b))))))))=>Some(Bit b)
 |Op c=>Some(C c)|_=>None end.
Definition select p n:=match view p,view n with Some i,Some j=>option_map(place from)(P.table i j)|_,_=>None end.
Definition table(p n:label):option(graph label nat):=match p,n with Old i,Old j=>option_map(place Old)(B.table i j)|_,_=>select p n end.
Lemma reflected s:view(from s)=Some s. Proof. destruct s;reflexivity. Qed.
Lemma faithful s k:view s=Some k->from k=s.
Proof. unfold view;repeat match goal with |-context[match ?s with _=>_ end]=>destruct s end;intros E;try discriminate;inversion E;reflexivity. Qed.
Lemma polar s:positive(from s)=P.pos s. Proof. destruct s;reflexivity. Qed.
Lemma ports s:arity(from s)=P.aux s. Proof. destruct s;reflexivity. Qed.
Lemma used p n g:P.table p n=Some g->table(from p)(from n)=Some(place from g).
Proof. destruct p,n;try discriminate;try (destruct k;discriminate);unfold table,select;rewrite ?reflected;intro H;rewrite H;reflexivity. Qed.
Lemma select_ok p n g:select p n=Some g-> positive p=true /\ positive n=false /\ Permutation.Permutation(free_names g)(seq 0(arity p+arity n)) /\
 bound_linear g /\ graph_arity arity g=true /\ size g<=12.
Proof. unfold select;destruct(view p)eqn:X,(view n)eqn:Y;try discriminate;destruct(P.table s s0)eqn:Z;try discriminate.
 intro E;injection E as <-;rewrite <-(faithful _ X),<-(faithful _ Y).
 destruct(@embedded _ _ from P.pos positive P.aux arity P.table 7 _ _ _ polar ports P.signature Z)as [U [N [W0 [D [A H]]]]];repeat split;try assumption;lia. Qed.
Theorem signature:rules_well_formed positive arity table 12.
Proof. intros [p|p][n|n]g E;try exact(select_ok _ _ E).
 unfold table in E;destruct(B.table p n)eqn:T0;try discriminate;injection E as <-;
 apply(@embedded _ _ Old B.pos positive B.aux arity B.table 12 p n _ (fun _=>eq_refl)(fun _=>eq_refl)B.signature T0). Qed.
Lemma transfer {A B0:Set}(f:A->term label B0) x d c y:W.path P.pos P.table x d c y->
 W.path positive table(graft from f x)d c(graft from f y).
Proof. induction 1;[constructor|]. eapply W.step;[|exact IHpath]. destruct H as [l r rhs E0].
 change (W.hit positive table(equation(sub_term f(rename from l))(sub_term f(rename from r)))1(graft from f rhs)).
 apply W.firing;apply(@RadixScatterNextOpen.graft_hit _ _ from P.pos positive P.table table polar used A B0 f _ _ _ E0).
Qed.
Lemma on_word {A:Set} bs:rename from(@P.word A bs)=rename syntax(T.word bs).
Proof. induction bs;[reflexivity|];change(@node label A (from(Bit a))[rename from(P.word bs)]=node(syntax(T.hd(Digit a)))[rename syntax(T.word bs)]);now rewrite IHbs. Qed.
Lemma on_syntax {A:Set} x:rename from(@P.tree A x)=rename syntax(drawing x).
Proof. induction x;cbn [P.tree drawing T.make rename map];rewrite !on_word,?IHx,?IHx1,?IHx2,?IHx3,?IHx4;reflexivity. Qed.
Lemma sub_word {A B0:Set} (f:A->term label B0)bs:sub_term f(rename from(P.word bs))=rename from(P.word bs).
Proof. induction bs;cbn [P.word rename sub_term map];rewrite ?IHbs;reflexivity. Qed.
Lemma sub_tree {A B0:Set}(f:A->term label B0)x:sub_term f(rename from(P.tree x))=rename from(P.tree x).
Proof. induction x;cbn [P.tree rename sub_term map];rewrite !sub_word,?IHx,?IHx1,?IHx2,?IHx3,?IHx4;reflexivity. Qed.
Definition empty {A:Set}:term label A:=node(Op P.Nil)[].
Definition forest {A:Set}(xs:list picked):term label A:=rename from(P.saved xs(P.ctl P.Nil[])).
Lemma sub_forest {A B0:Set}(f:A->term label B0)xs:sub_term f(forest xs)=forest xs.
Proof. induction xs as [|[b x]xs IH];[reflexivity|unfold forest in *;cbn [P.saved P.ctl rename sub_term map];rewrite sub_tree,IH;reflexivity]. Qed.
Definition handler {A:Set}(o:term label A):=node(Op(P.Visit File))[node(Op P.Stop)[];empty;o].
Lemma charged {A:Set} x:weight x<=agents(@drawing A x).
Proof. induction x;cbn [weight arg drawing T.make agents map fold_right];rewrite T.word_agents;lia. Qed.
Theorem extracted {A:Set} pt f(o:term label A):T.represents pt(CompactRecords.library_node f)->
 exists xs d,Forall2 meaning xs(RadixOperands.file_operands f) /\ W.path positive table(equation(rename syntax pt)(handler o))d d(equation(forest xs)o) /\
 d<=3*agents pt.
Proof. intro Tree;destruct(complete Tree)as [x [-> E]];destruct(@P.file_scan unit x(var tt))as [d [X D]].
 exists(choose File x []),d;split;[apply selected_operands;exact(eq_sym E)|].
 pose proof(@transfer unit A (fun _=>o) _ _ _ _ X)as Path.
 change(W.path positive table(equation(sub_term(fun _:unit=>o)(rename from(P.tree x)))(handler o))d d
 (equation(sub_term(fun _:unit=>o)(forest(choose File x [])))o))in Path;rewrite sub_tree,on_syntax,sub_forest in Path.
 split;[exact Path|pose proof(@charged A x);lia].
Qed.
Print Assumptions extracted.
