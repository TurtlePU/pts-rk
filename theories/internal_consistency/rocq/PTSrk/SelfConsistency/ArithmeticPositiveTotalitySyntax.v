(** Bounded syntax for constructing original Positive witnesses inside EA.
    Carrier capacity is explicit; no numeral existence is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax
  ArithmeticPrefixRules ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticPairEnvelope ArithmeticNumericEnvelopes.
Module ArithmeticPositiveTotalitySyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.
Definition certificate W T n:=BEx (Exp (exponent n))
  (And (code_bound (shift_term n) (Var 0))
    (fact (shift_term T) (Succ (shift_term W)) Positive [Var 0;shift_term n])).
Definition total W T n:=Imp (Le (Succ Zero) n) (Imp (Le (head_limit n) W) (certificate W T n)).
Definition property W T:=total (shift_term W) (shift_term T) (Var 0).
Lemma code_bound_subst n a s : subst_formula s (code_bound n a)=code_bound (subst_term s n) (subst_term s a).
Proof. unfold code_bound,envelope;cbn [subst_formula subst_term];rewrite numeral_subst,exponent_subst;reflexivity. Qed.
Lemma certificate_bounded W T n : bounded (certificate W T n).
Proof. apply bounded_ex,bounded_and;[constructor|apply fact_bounded]. Qed.
Lemma total_bounded W T n : bounded (total W T n).
Proof. apply bounded_imp;[constructor|apply bounded_imp;[constructor|apply certificate_bounded]]. Qed.
Lemma certificate_rename W T n f : rename_formula f (certificate W T n)=
  certificate (rename_term f W) (rename_term f T) (rename_term f n).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite ?exponent_rename,?numeral_rename,?code_bound_rename,?fact_rename,?rename_shift;
  cbn [map rename_term lift_rename];rewrite ?rename_shift;reflexivity. Qed.
Lemma certificate_subst W T n s : subst_formula s (certificate W T n)=
  certificate (subst_term s W) (subst_term s T) (subst_term s n).
Proof. unfold certificate,BEx;cbn [subst_formula subst_term];rewrite ?exponent_subst,?numeral_subst,?code_bound_subst,?fact_subst,?lift_shift;
  cbn [map subst_term lift_subst];rewrite ?lift_shift;reflexivity. Qed.
Lemma total_rename W T n f : rename_formula f (total W T n)=
  total (rename_term f W) (rename_term f T) (rename_term f n).
Proof. unfold total;cbn [rename_formula rename_term];rewrite head_limit_rename,certificate_rename;reflexivity. Qed.
Lemma total_subst W T n s : subst_formula s (total W T n)=
  total (subst_term s W) (subst_term s T) (subst_term s n).
Proof. unfold total;cbn [subst_formula subst_term];rewrite head_limit_subst,certificate_subst;reflexivity. Qed.
Lemma property_inst W T n : inst n (property W T)=total W T n.
Proof. unfold property,inst;rewrite total_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T f : rename_formula (lift_rename f) (property W T)=
  property (rename_term f W) (rename_term f T).
Proof. unfold property;rewrite total_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T : past (property W T)=before (property (shift_term W) (shift_term T)) (Var 0).
Proof. unfold past,insert;rewrite property_rename;reflexivity. Qed.
Definition use_total G W T n (H:derives G (total W T n))
  (HN:derives G (Le (Succ Zero) n)) (HW:derives G (Le (head_limit n) W)) : derives G (certificate W T n).
Proof. exact (imp_elim _ _ _ (imp_elim _ _ _ H HN) HW). Defined.
Definition prior_value G W T n q (H:derives G (before (property W T) n))
  (HQ:derives G (Le (Succ q) n)) : derives G (total W T q).
Proof. pose proof (use_row G _ n q H HQ) as K;rewrite property_inst in K;exact K. Defined.
Definition introduce G W T n a (HB:derives G (code_bound n a))
  (HF:derives G (fact T (Succ W) Positive [a;n])) : derives G (certificate W T n).
Proof.
  apply (ex_intro _ _ a).
  cbn [inst subst_formula subst_term replace_zero];rewrite code_bound_subst,fact_subst;
    cbn [map subst_term replace_zero];rewrite !instantiate_shift_term.
  apply and_intro;[|apply and_intro;assumption].
  eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticAdditionCancellation.extend_right|exact HB].
Defined.
End ArithmeticPositiveTotalitySyntax.
Print Assumptions ArithmeticPositiveTotalitySyntax.prior_value.
Print Assumptions ArithmeticPositiveTotalitySyntax.introduce.
