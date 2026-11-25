(** Bounded Shift/scope preservation with every context length, cutoff and
    output code quantified. The new root head bound is retained explicitly. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution
  ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts.
Module ArithmeticShiftScopeSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition at_code W T t:=BAll W (BAll (shift_term W) (BAll (shift_term (shift_term W))
  (Imp (fact (shift_term (shift_term (shift_term T))) (Succ (shift_term (shift_term (shift_term W)))) Scope
      [Var 2;shift_term (shift_term (shift_term t))])
    (Imp (fact (shift_term (shift_term (shift_term T))) (Succ (shift_term (shift_term (shift_term W)))) Shift
        [Var 1;shift_term (shift_term (shift_term t));Var 0])
      (Imp (Le (invoke Scope [Succ (Var 2);Var 0]) (shift_term (shift_term (shift_term W))))
        (fact (shift_term (shift_term (shift_term T))) (Succ (shift_term (shift_term (shift_term W)))) Scope [Succ (Var 2);Var 0])))))).
Definition property W T:=at_code (shift_term W) (shift_term T) (Var 0).
Lemma at_bounded W T t : bounded (at_code W T t).
Proof. apply bounded_all,bounded_all,bounded_all,bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply fact_bounded]]]. Qed.
Lemma at_rename W T t f : rename_formula f (at_code W T t)=at_code (rename_term f W) (rename_term f T) (rename_term f t).
Proof. unfold at_code,BAll;cbn [rename_formula rename_term];rewrite !fact_rename,!invoke_rename,!rename_shift;
  cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma at_subst W T t s : subst_formula s (at_code W T t)=at_code (subst_term s W) (subst_term s T) (subst_term s t).
Proof. unfold at_code,BAll;cbn [subst_formula subst_term];rewrite !fact_subst,!invoke_subst,!lift_shift;
  cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Lemma property_inst W T t : inst t (property W T)=at_code W T t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T f : rename_formula (lift_rename f) (property W T)=property (rename_term f W) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T : past (property W T)=before (property (shift_term W) (shift_term T)) (Var 0).
Proof. unfold past,insert;rewrite property_rename;reflexivity. Qed.
Ltac instantiated H := cbn [inst subst_formula subst_term replace_zero] in H;
  repeat (progress (rewrite ?fact_subst,?invoke_subst,?lift_shift,?instantiate_shift_term in H;
    cbn [map subst_term replace_zero lift_subst shift_term rename_term] in H)).
Definition use_at G W T t n k u (H:derives G (at_code W T t))
  (HS:derives G (fact T (Succ W) Scope [n;t])) (HF:derives G (fact T (Succ W) Shift [k;t;u]))
  (HB:derives G (Le (invoke Scope [Succ n;u]) W)) : derives G (fact T (Succ W) Scope [Succ n;u]).
Proof.
  assert (HN:derives G (Le n W)) by (apply reflects;exact (field_bound G T (Succ W) Scope [n;t] 0 HS)).
  assert (HK:derives G (Le k W)) by (apply reflects;exact (field_bound G T (Succ W) Shift [k;t;u] 0 HF)).
  assert (HU:derives G (Le u W)) by (apply reflects;exact (field_bound G T (Succ W) Shift [k;t;u] 2 HF)).
  pose proof (all_elim G _ n H) as H1;instantiated H1.
  pose proof (all_elim G _ k (imp_elim _ _ _ H1 HN)) as H2;instantiated H2.
  pose proof (all_elim G _ u (imp_elim _ _ _ H2 HK)) as H3;instantiated H3.
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H3 HU) HS) HF) HB).
Defined.
Definition prior_value G W T t a (H:derives G (before (property W T) t))
  (HA:derives G (Le (Succ a) t)) : derives G (at_code W T a).
Proof. pose proof (use_row G _ t a H HA) as K;rewrite property_inst in K;exact K. Defined.
End ArithmeticShiftScopeSyntax.
Print Assumptions ArithmeticShiftScopeSyntax.use_at.
Print Assumptions ArithmeticShiftScopeSyntax.prior_value.
