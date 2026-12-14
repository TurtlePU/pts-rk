(** Internal bounds hold on every row of the cost checker, at its actual
    token and serialized witness. No assumption about standard numbers or
    about the four witnesses of the observer model occurs in these bounds. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Export Budget.
From PTSrk.SelfConsistency Require Import ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition form_pred t:=formed t (Var 0)(Var 1).
Definition weight_pred t:=funded t (Var 0)(Var 1)(Var 2)(Var 3).
Local Ltac shrink := first [apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound|
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound];
 first[apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound]].
Local Ltac subrow G e I C idx t :=
 let c:=constr:(C idx _ _ eq_refl) in
 lazymatch type of c with derives _ (fact _ _ _ ?ys)=>
 exact (here_prior G false _ _ e _ t ys I eq_refl ltac:(shrink) c) end.
Lemma form_cases:cases false true (Eq Zero Zero) form_pred.
Proof.
 intros t k inc;destruct t,k;cbn [group In] in inc;try solve [exfalso;intuition discriminate];intros G e M C _ I.
 - apply form_ground.
 - apply form_arrow;[subrow G e I C 0 false|subrow G e I C 1 true].
 - apply form_empty.
 - apply form_cons;[subrow G e I C 0 true|subrow G e I C 1 false].
Qed.
Lemma form_bound_at G e t q p (M:derives G(globals false e))(P:derives G(ask(e 1)(e 0)(fm t q p))):
 derives G(formed t q p).
Proof.
 pose proof(RowInduction.run false true (Eq Zero Zero) form_pred
 ltac:(intro b;unfold form_pred,formed,paid,ArithmeticPairEnvelope.envelope;repeat constructor)
 form_cases G e t [q;p] eq_refl M (eq_reflexivity _ _) P) as F;destruct t;exact F.
Qed.
Lemma global_sub s e:subst_formula e(globals s Var)=globals s e.
Proof. unfold globals;rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma weight_cases:cases false false (globals false Var) weight_pred.
Proof.
 intros t k inc;destruct t,k;cbn [group In] in inc;try solve [exfalso;intuition discriminate];intros G e M C _ I;rewrite global_sub in M.
 - apply weight_sort.
 - apply weight_var;exact(form_bound_at G e true _ _ M (C 0 _ _ eq_refl)).
 - apply weight_lam;[exact(form_bound_at G e false _ _ M (C 0 _ _ eq_refl))|subrow G e I C 1 true].
 - apply (weight_app _ _ _ _ _ _ (Var 5));[exact(form_bound_at G e true _ _ M (C 0 _ _ eq_refl))|subrow G e I C 1 true|subrow G e I C 2 false].
 - apply weight_nil.
 - apply weight_cons;[subrow G e I C 0 true|subrow G e I C 1 false].
Qed.
Definition params V K:env:=with_fields [V;K] (fun _=>Zero).
Theorem mass_bounds G V K t q p (M:derives G(CostProgram.model V K))(P:derives G(ask K V(fm t q p))):
 derives G(formed t q p).
Proof. exact(form_bound_at G(params V K)t q p M P). Qed.
Theorem weight_bounds G V K t q d p k (M:derives G(CostProgram.model V K))(P:derives G(ask K V(wt t q d p k))):
 derives G(funded t q d p k).
Proof.
 assert (small:forall b,bounded(weight_pred b)) by (intro b;unfold weight_pred,funded,formed,paid,ArithmeticPairEnvelope.envelope;repeat constructor).
 pose proof(RowInduction.run false false (globals false Var) weight_pred small weight_cases G(params V K)t [q;d;p;k]
   eq_refl M ltac:(rewrite global_sub;exact M) P) as F;destruct t;exact F.
Qed.
Theorem accepted_bounds G V H U K t a E s q d p k (M:derives G(CostProgram.model U K))
 (P:derives G(accepted V H U K t a E s q d p k)):
 derives G(And(Le k(upper p d))(And(Le q(code_limit t p))(Le d(code_limit t k)))).
Proof.
 pose proof(weight_bounds _ _ _ _ _ _ _ _ M(and_right _ _ _ P)) as F.
 pose proof(and_right _ _ _(and_right _ _ _ F)) as C;apply and_intro;[exact(and_left _ _ _ C)|apply and_intro;apply ceiling].
 - exact(and_right _ _ _(and_right _ _ _(and_left _ _ _ F))).
 - exact(and_right _ _ _ C).
Qed.
Print Assumptions mass_bounds.
Print Assumptions weight_bounds.
Print Assumptions accepted_bounds.
