(** A bounded predicate for a polynomial bound on every original Shift. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallBounds ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticPairSquaring.
Module ArithmeticShiftPolynomialSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticPairSquaring.ArithmeticPairSquaring.
Definition result t u:=Le u (square t).
Lemma result_rename t u f : rename_formula f (result t u)=result (rename_term f t) (rename_term f u).
Proof. reflexivity. Qed.
Lemma result_subst t u f : subst_formula f (result t u)=result (subst_term f t) (subst_term f u).
Proof. reflexivity. Qed.
Definition at_code W T t:=BAll W (BAll (shift_term W)
 (Imp (fact (shift_term (shift_term T)) (Succ (shift_term (shift_term W))) Shift
 [Var 1;shift_term (shift_term t);Var 0]) (result (shift_term (shift_term t)) (Var 0)))).
Definition property W T:=at_code (shift_term W) (shift_term T) (Var 0).
Lemma at_bounded W T t : bounded (at_code W T t).
Proof. apply bounded_all,bounded_all,bounded_imp;[apply fact_bounded|constructor]. Qed.
Lemma at_rename W T t f : rename_formula f (at_code W T t)=
 at_code (rename_term f W) (rename_term f T) (rename_term f t).
Proof. unfold at_code,BAll;cbn [rename_formula rename_term];rewrite fact_rename,result_rename,!rename_shift;
 cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma at_subst W T t s : subst_formula s (at_code W T t)=
 at_code (subst_term s W) (subst_term s T) (subst_term s t).
Proof. unfold at_code,BAll;cbn [subst_formula subst_term];rewrite fact_subst,result_subst,!lift_shift;
 cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Lemma property_inst W T t : inst t (property W T)=at_code W T t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T f : rename_formula (lift_rename f) (property W T)=
 property (rename_term f W) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T : past (property W T)=before (property (shift_term W) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W T t k u (H:derives G (at_code W T t))
 (HF:derives G (fact T (Succ W) Shift [k;t;u])) : derives G (result t u).
Proof.
 assert (HK:derives G (Le k W)) by (apply reflects;exact (field_bound G T (Succ W) Shift [k;t;u] 0 HF)).
 assert (HU:derives G (Le u W)) by (apply reflects;exact (field_bound G T (Succ W) Shift [k;t;u] 2 HF)).
 pose proof (all_elim G _ k H) as H1.
 cbn [inst subst_formula subst_term replace_zero] in H1.
 repeat rewrite lift_shift in H1;repeat rewrite instantiate_shift_term in H1.
 pose proof (imp_elim _ _ _ H1 HK) as H2.
 pose proof (all_elim G _ u H2) as H3.
 cbn [inst subst_formula subst_term replace_zero] in H3.
 repeat (progress (rewrite ?fact_subst,?result_subst,?lift_shift,?instantiate_shift_term in H3;
 cbn [map subst_term replace_zero lift_subst shift_term rename_term] in H3)).
 exact (imp_elim _ _ _ (imp_elim _ _ _ H3 HU) HF).
Defined.
Definition prior G W T t a k u (H:derives G (before (property W T) t))
 (HA:derives G (Le (Succ a) t)) (HF:derives G (fact T (Succ W) Shift [k;a;u])) : derives G (result a u).
Proof. pose proof (use_row G _ t a H HA) as K;rewrite property_inst in K;
 exact (use_at G W T a k u K HF). Defined.
End ArithmeticShiftPolynomialSyntax.
Print Assumptions ArithmeticShiftPolynomialSyntax.use_at.
