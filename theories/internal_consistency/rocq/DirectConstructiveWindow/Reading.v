(** The answer proposition is fixed for one search. Quantifiers range over
    ordinary naturals. A disjunction or existential supplies its eliminator
    into that same answer. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PTSrk.SelfConsistency Require ArithmeticFormulaSubstitution.
From DirectWindow Require Import Window Replay Sequent.
Import E ListNotations.
Section Reading.
Variable R : Prop.
Definition J (P:Prop) := (P -> R) -> R.
Definition bit (b:bool) := if b then True else R.
Lemma decide_relative P : J (P \/ (P -> R)).
Proof. unfold J; tauto. Qed.
Lemma bits b : bit b <-> b=true \/ R.
Proof. destruct b;cbn [bit];intuition discriminate. Qed.
Fixpoint truth v a : Prop := match a with
| Eq s t => bit (term_value v s =? term_value v t)
| Le s t => bit (term_value v s <=? term_value v t)
| Bot => R
| And b c => truth v b /\ truth v c
| Imp b c => truth v b -> truth v c
| Or b c => J (truth v b \/ truth v c)
| All b => forall x,truth (extend x v) b
| Ex b => J (exists x,truth (extend x v) b)
end.
Lemma explode a : forall v, R -> truth v a.
Proof.
 induction a;cbn [truth];intros;try unfold J;try solve[tauto|auto].
 all:apply bits;auto.
Qed.
Lemma stable a : forall v,J(truth v a)->truth v a.
Proof.
 induction a;intro v;cbn [truth];unfold J in *.
 - destruct(_ =? _);cbn [bit];tauto.
 - destruct(_ <=? _);cbn [bit];tauto.
 - tauto.
 - intros h x;apply IHa2;tauto.
 - intro h;split;[apply IHa1|apply IHa2];tauto.
 - tauto.
 - intros h x;apply IHa;firstorder.
 - tauto.
Qed.
Lemma equiv a : forall v w f,(forall i,term_value v(f i)=w i) ->
 (truth v(subst_formula f a) <-> truth w a).
Proof.
 induction a;intros v w f eq;cbn [subst_formula truth];try tauto.
 all:try solve[rewrite !subst_term_value, !(term_ext _ _ _ eq);reflexivity].
 all:try solve[pose proof(IHa1 v w f eq);pose proof(IHa2 v w f eq);unfold J;tauto].
 all:assert(inner:forall x,truth (extend x v)(subst_formula(lift_subst f)a) <-> truth(extend x w)a)
 by (intro x;apply IHa;intro i;rewrite lifted_value;destruct i;cbn;auto).
 - split;intros h x;apply inner,h.
 - unfold J;split;intros h use;apply h;intros [x hx];apply use;exists x;apply inner,hx.
Qed.
Lemma replaced a t v : truth v(inst t a) <-> truth(extend(term_value v t)v)a.
Proof. apply equiv;intros [|i];reflexivity. Qed.
Lemma renamed a f v : truth v(rename_formula f a) <-> truth(fun i=>v(f i))a.
Proof.
 rewrite <-(ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution.subst_formula_identity (rename_formula f a)),
   ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution.subst_rename_formula.
 apply equiv;reflexivity.
Qed.
Lemma agreement a : forall v w,(forall i,i<arity a->v i=w i) -> (truth v a <-> truth w a).
Proof.
 induction a;intros v w eq;cbn [arity] in eq;cbn [truth].
 all:try solve[rewrite (term_agree t v w ltac:(intros;apply eq;lia)),(term_agree t0 v w ltac:(intros;apply eq;lia));reflexivity|tauto].
 all:try solve[pose proof(IHa1 v w ltac:(intros;apply eq;lia));pose proof(IHa2 v w ltac:(intros;apply eq;lia));unfold J;tauto].
 all:assert(inner:forall x,truth(extend x v)a <-> truth(extend x w)a) by
   (intro;apply IHa;intros [|i] hi;cbn;auto;apply eq;lia).
 - split;intros h x;apply inner,h.
 - unfold J;split;intros h use;apply h;intros [x hx];apply use;exists x;apply inner,hx.
Qed.
End Reading.
Print Assumptions stable.
Print Assumptions equiv.
