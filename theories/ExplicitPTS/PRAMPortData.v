From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetNativeRules RAMPortGraph RAMPortAlgebra.
Import ListNotations.
Set Universe Polymorphism.
Section Data.
Context {S:Set}(D:head->S).
Fixpoint datum {A:Set}(f:nat->term S A)t:=match t with
 |Wire i=>f i|Nil=>node(D E)[]|Blank=>node(D B)[]|Bit b t=>node(D(Digit b))[datum f t]
 |Leaf x=>node(D L)[datum f x]|Cell x y=>node(D C)[datum f x;datum f y]|Fork x y=>node(D F)[datum f x;datum f y]
 |LeftFrame x y=>node(D KL)[datum f x;datum f y]|RightFrame x y z=>node(D KR)[datum f x;datum f y;datum f z]
 |LastFrame x=>node(D KD)[datum f x]end.
Lemma mapped {A B:Set} t(f:nat->term S A)(g:A->term S B):sub_term g(datum f t)=datum(fun i=>sub_term g(f i))t.
Proof. induction t;cbn [datum sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma glued {A:Set} t env(f:nat->term S A):datum f(plug env t)=datum(fun i=>datum f(nth i env Nil))t.
Proof. induction t;cbn [datum plug];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma agreement {A:Set} t(f g:nat->term S A):(forall i,In i(wires t)->f i=g i)->datum f t=datum g t.
Proof. induction t;intro H;cbn [datum];try(apply H;now left);try reflexivity;cbn [wires] in H;
 repeat match goal with J:(forall i,In i(wires ?u)->_)->_ |-context[datum f ?u]=>rewrite J by(intros i U;apply H;repeat rewrite in_app_iff;tauto)end;reflexivity. Qed.
Lemma seen {A:Set} t(f:nat->term S A)h ch:inspect t=Some(h,ch)->datum f t=node(D h)(map(datum f)ch).
Proof. destruct t;intro H;cbn [inspect] in H;try discriminate;inversion H;reflexivity. Qed.
Lemma labels t:names(datum var t)=wires t.
Proof. induction t;cbn [datum names wires flat_map];rewrite ?IHt,?IHt1,?IHt2,?IHt3,?app_nil_r;reflexivity. Qed.
Lemma count t:RAMPortGraph.agents(datum var t)=NetWords.agents t.
Proof. induction t;cbn [datum RAMPortGraph.agents NetWords.agents map fold_right];rewrite ?IHt,?IHt1,?IHt2,?IHt3;lia. Qed.
Lemma fields ts:flat_map names(map(datum var)ts)=flat_map wires ts.
Proof. induction ts;cbn [flat_map map];now rewrite ?labels,?IHts. Qed.
Lemma counts ts:fold_right Nat.add 0(map RAMPortGraph.agents(map(datum var)ts))=fold_right Nat.add 0(map NetWords.agents ts).
Proof. induction ts;cbn [fold_right map];now rewrite ?count,?IHts. Qed.
Lemma arities ar t:(forall h,ar(D h)=NetWords.arity h)->term_arity ar(datum var t)=true.
Proof. intro H;induction t;cbn [datum term_arity length forallb];rewrite ?H,?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma field_arities ar ts:(forall h,ar(D h)=NetWords.arity h)->forallb(term_arity ar)(map(datum var)ts)=true.
Proof. intro H;induction ts;cbn [forallb map];now rewrite ?arities,?IHts by assumption. Qed.
End Data.
