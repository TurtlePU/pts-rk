(** Push functionality with fixed ambient size and substituted value. Only
    the binder cutoff decreases, so the bounded invariant needs two witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram.
Module ArithmeticPushFunctionSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition unique W T n u m:=BAll W (BAll (shift_term W)
  (Imp (fact (shift_term (shift_term T)) (Succ (shift_term (shift_term W))) (slot Push)
    [shift_term (shift_term m);shift_term (shift_term n);shift_term (shift_term u);Var 1])
    (Imp (fact (shift_term (shift_term T)) (Succ (shift_term (shift_term W))) (slot Push)
      [shift_term (shift_term m);shift_term (shift_term n);shift_term (shift_term u);Var 0]) (Eq (Var 1) (Var 0))))).
Definition property W T n u:=unique (shift_term W) (shift_term T) (shift_term n) (shift_term u) (Var 0).
Lemma unique_bounded W T n u m : bounded (unique W T n u m).
Proof. apply bounded_all,bounded_all,bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|constructor]]. Qed.
Lemma unique_rename W T n u m f : rename_formula f (unique W T n u m)=
  unique (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f u) (rename_term f m).
Proof. unfold unique,BAll;cbn [rename_formula rename_term];rewrite !fact_rename,!rename_shift;
  cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma unique_subst W T n u m s : subst_formula s (unique W T n u m)=
  unique (subst_term s W) (subst_term s T) (subst_term s n) (subst_term s u) (subst_term s m).
Proof. unfold unique,BAll;cbn [subst_formula subst_term];rewrite !fact_subst,!lift_shift;
  cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Lemma property_inst W T n u m : inst m (property W T n u)=unique W T n u m.
Proof. unfold property,inst;rewrite unique_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T n u f : rename_formula (lift_rename f) (property W T n u)=
  property (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f u).
Proof. unfold property;rewrite unique_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T n u : past (property W T n u)=
  before (property (shift_term W) (shift_term T) (shift_term n) (shift_term u)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition apply_unique G W T n u m E F (HU:derives G (unique W T n u m))
  (HE:derives G (fact T (Succ W) (slot Push) [m;n;u;E]))
  (HF:derives G (fact T (Succ W) (slot Push) [m;n;u;F])) : derives G (Eq E F).
Proof.
  pose proof (all_elim G _ E HU) as D.
  cbn [inst subst_formula subst_term replace_zero] in D.
  repeat rewrite lift_shift in D;repeat rewrite instantiate_shift_term in D.
  assert (BE:derives G (Le E W)) by (apply reflects;exact (field_bound G T (Succ W) (slot Push) [m;n;u;E] 3 HE)).
  assert (BF:derives G (Le F W)) by (apply reflects;exact (field_bound G T (Succ W) (slot Push) [m;n;u;F] 3 HF)).
  pose proof (all_elim G _ F (imp_elim _ _ _ D BE)) as K.
  cbn [inst subst_formula subst_term replace_zero] in K.
  repeat (progress (rewrite ?fact_subst,?lift_shift,?instantiate_shift_term in K;
    cbn [map subst_term replace_zero lift_subst shift_term rename_term] in K)).
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ K BF) HE) HF).
Defined.
Definition prior_value G W T n u m j (HP:derives G (before (property W T n u) m))
  (HJ:derives G (Le (Succ j) m)) : derives G (unique W T n u j).
Proof. pose proof (use_row G _ m j HP HJ) as D;rewrite property_inst in D;exact D. Defined.
End ArithmeticPushFunctionSyntax.
Print Assumptions ArithmeticPushFunctionSyntax.apply_unique.
Print Assumptions ArithmeticPushFunctionSyntax.prior_value.
