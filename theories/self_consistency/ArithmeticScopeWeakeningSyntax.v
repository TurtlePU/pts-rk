(** Bounded scope weakening property. Both context lengths are quantified;
    the target's actual carrier bound is explicit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
  ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
  ArithmeticCheckerProgram ArithmeticCheckerFacts.
Module ArithmeticScopeWeakeningSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition stable W T t:=BAll W (BAll (shift_term W)
  (Imp (Le (Var 1) (Var 0))
    (Imp (fact (shift_term (shift_term T)) (Succ (shift_term (shift_term W))) Scope [Var 1;shift_term (shift_term t)])
      (Imp (Le (invoke Scope [Var 0;shift_term (shift_term t)]) (shift_term (shift_term W)))
        (fact (shift_term (shift_term T)) (Succ (shift_term (shift_term W))) Scope [Var 0;shift_term (shift_term t)]))))).
Definition property W T:=stable (shift_term W) (shift_term T) (Var 0).
Lemma stable_bounded W T t : bounded (stable W T t).
Proof. apply bounded_all,bounded_all,bounded_imp;[constructor|apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply fact_bounded]]]. Qed.
Lemma stable_rename W T t f : rename_formula f (stable W T t)=
  stable (rename_term f W) (rename_term f T) (rename_term f t).
Proof. unfold stable,BAll;cbn [rename_formula rename_term];rewrite !fact_rename,!invoke_rename,!rename_shift;
  cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma stable_subst W T t s : subst_formula s (stable W T t)=
  stable (subst_term s W) (subst_term s T) (subst_term s t).
Proof. unfold stable,BAll;cbn [subst_formula subst_term];rewrite !fact_subst,!invoke_subst,!lift_shift;
  cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Lemma property_inst W T t : inst t (property W T)=stable W T t.
Proof. unfold property,inst;rewrite stable_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T f : rename_formula (lift_rename f) (property W T)=property (rename_term f W) (rename_term f T).
Proof. unfold property;rewrite stable_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T : past (property W T)=before (property (shift_term W) (shift_term T)) (Var 0).
Proof. unfold past,insert;rewrite property_rename;reflexivity. Qed.
Definition use_stable G W T t n m (H:derives G (stable W T t)) (HN:derives G (Le n m))
  (HF:derives G (fact T (Succ W) Scope [n;t])) (HB:derives G (Le (invoke Scope [m;t]) W)) :
  derives G (fact T (Succ W) Scope [m;t]).
Proof.
  pose proof (all_elim G _ n H) as H1.
  cbn [inst subst_formula subst_term replace_zero] in H1.
  repeat rewrite lift_shift in H1;repeat rewrite instantiate_shift_term in H1.
  assert (HNB:derives G (Le n W)) by (apply reflects;exact (field_bound G T (Succ W) Scope [n;t] 0 HF)).
  pose proof (all_elim G _ m (imp_elim _ _ _ H1 HNB)) as H2.
  cbn [inst subst_formula subst_term replace_zero] in H2.
  repeat (progress (rewrite ?fact_subst,?invoke_subst,?lift_shift,?instantiate_shift_term in H2;
    cbn [map subst_term replace_zero lift_subst shift_term rename_term] in H2)).
  assert (HMB:derives G (Le m W)) by (eapply transitive;[exact (call_field G Scope [m;t] 0)|exact HB]).
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H2 HMB) HN) HF) HB).
Defined.
Definition prior_value G W T t a (H:derives G (before (property W T) t))
  (HA:derives G (Le (Succ a) t)) : derives G (stable W T a).
Proof. pose proof (use_row G _ t a H HA) as K;rewrite property_inst in K;exact K. Defined.
End ArithmeticScopeWeakeningSyntax.
Print Assumptions ArithmeticScopeWeakeningSyntax.use_stable.
Print Assumptions ArithmeticScopeWeakeningSyntax.prior_value.
