(** Bounded encoding-uniqueness predicates for the original binary numeral facts.
    Their action laws support actual EA course-of-values induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax
  ArithmeticPrefixRules ArithmeticCheckerProgram ArithmeticCheckerFacts.
Module ArithmeticEncodingFunctionSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition unique W T n op x:=BAll W (BAll (shift_term W)
  (Imp (fact (shift_term (shift_term T)) (shift_term (shift_term n)) op [shift_term (shift_term x);Var 1])
    (Imp (fact (shift_term (shift_term T)) (shift_term (shift_term n)) op [Var 0;Var 1])
      (Eq (shift_term (shift_term x)) (Var 0))))).
Definition property W T n op:=unique (shift_term W) (shift_term T) (shift_term n) op (Var 0).
Lemma unique_bounded W T n op x : bounded (unique W T n op x).
Proof. apply bounded_all,bounded_all,bounded_imp;[apply fact_bounded|].
  apply bounded_imp;[apply fact_bounded|constructor]. Qed.
Lemma unique_rename W T n op x f : rename_formula f (unique W T n op x)=
  unique (rename_term f W) (rename_term f T) (rename_term f n) op (rename_term f x).
Proof. unfold unique,BAll;cbn [rename_formula rename_term];rewrite !fact_rename,!rename_shift;
  cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma unique_subst W T n op x s : subst_formula s (unique W T n op x)=
  unique (subst_term s W) (subst_term s T) (subst_term s n) op (subst_term s x).
Proof. unfold unique,BAll;cbn [subst_formula subst_term];rewrite !fact_subst,!lift_shift;
  cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Lemma property_inst W T n op x : inst x (property W T n op)=unique W T n op x.
Proof. unfold property,inst;rewrite unique_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T n op f : rename_formula (lift_rename f) (property W T n op)=
  property (rename_term f W) (rename_term f T) (rename_term f n) op.
Proof. unfold property;rewrite unique_rename,!rename_shift;reflexivity. Qed.
Definition apply_unique G W T n op x y z (H:derives G (unique W T n op x))
  (HY:derives G (Le y W)) (HZ:derives G (Le z W))
  (HF:derives G (fact T n op [x;y])) (HK:derives G (fact T n op [z;y])) : derives G (Eq x z).
Proof.
  pose proof (all_elim G _ y H) as H1.
  cbn [inst subst_formula subst_term replace_zero] in H1.
  repeat rewrite lift_shift in H1;repeat rewrite instantiate_shift_term in H1.
  pose proof (imp_elim _ _ _ H1 HY) as H2.
  pose proof (all_elim G _ z H2) as H3.
  cbn [inst subst_formula subst_term replace_zero] in H3.
  repeat (progress (rewrite ?fact_subst,?lift_shift,?instantiate_shift_term in H3;
    cbn [map subst_term replace_zero lift_subst shift_term rename_term] in H3)).
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H3 HZ) HF) HK).
Defined.
Definition prior_value G W T n op x a
  (HP:derives G (before (property W T n op) x)) (HA:derives G (Le (Succ a) x)) :
  derives G (unique W T n op a).
Proof. pose proof (use_row G _ x a HP HA) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticEncodingFunctionSyntax.
Print Assumptions ArithmeticEncodingFunctionSyntax.apply_unique.
Print Assumptions ArithmeticEncodingFunctionSyntax.prior_value.
