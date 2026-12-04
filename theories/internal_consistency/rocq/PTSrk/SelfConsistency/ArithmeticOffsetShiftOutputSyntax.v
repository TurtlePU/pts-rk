(** Bounded construction result for offset renaming. Both the actual fact
    and its source-dependent output-code envelope are retained. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOffsetShiftProgram ArithmeticOffsetShiftEnvelopes.
Module ArithmeticOffsetShiftOutputSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOffsetShiftEnvelopes.ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftProgram.ArithmeticOffsetShiftProgram.
Definition certificate W T d n k t:=BEx (Exp (exponent d n t))
  (And (ArithmeticPairEnvelope.envelope (exponent (shift_term d) (shift_term n) (shift_term t)) (Var 0))
    (fact (shift_term T) (Succ (shift_term W)) (shift_term k) (shift_term d) (shift_term t) (Var 0))).
Lemma certificate_bounded W T d n k t : bounded (certificate W T d n k t).
Proof. apply bounded_ex,bounded_and;[constructor|apply fact_bounded]. Qed.
Lemma certificate_rename W T d n k t f : rename_formula f (certificate W T d n k t)=
  certificate (rename_term f W) (rename_term f T) (rename_term f d) (rename_term f n) (rename_term f k) (rename_term f t).
Proof.
  unfold certificate,BEx;cbn [rename_formula rename_term];rewrite ?exponent_rename,?envelope_rename,?fact_rename,?rename_shift;
  cbn [map rename_term lift_rename];rewrite ?exponent_rename,?rename_shift;reflexivity.
Qed.
Lemma certificate_subst W T d n k t f : subst_formula f (certificate W T d n k t)=
  certificate (subst_term f W) (subst_term f T) (subst_term f d) (subst_term f n) (subst_term f k) (subst_term f t).
Proof.
  unfold certificate,BEx;cbn [subst_formula subst_term];rewrite ?exponent_subst,?ArithmeticNaturalTotality.envelope_subst,?fact_subst,?lift_shift;
  cbn [map subst_term lift_subst];rewrite ?exponent_subst,?lift_shift;reflexivity.
Qed.
Definition introduce G W T d n k t u (HB:derives G (ArithmeticPairEnvelope.envelope (exponent d n t) u))
  (HF:derives G (fact T (Succ W) k d t u)) : derives G (certificate W T d n k t).
Proof.
  apply (ex_intro _ _ u).
  cbn [inst subst_formula subst_term replace_zero];rewrite ArithmeticNaturalTotality.envelope_subst,fact_subst;
    cbn [map subst_term replace_zero];rewrite !exponent_subst,!instantiate_shift_term.
  apply and_intro;[|apply and_intro;assumption].
  eapply transitive;[apply extend_right|exact HB].
Defined.
Definition input_equal G W T d n k t s (E:derives G (Eq t s)) (H:derives G (certificate W T d n k t)) :
  derives G (certificate W T d n k s).
Proof.
  pose proof (eq_subst G t s (certificate (shift_term W) (shift_term T) (shift_term d) (shift_term n) (shift_term k) (Var 0))) as D.
  unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
  exact (D E H).
Defined.
End ArithmeticOffsetShiftOutputSyntax.
Print Assumptions ArithmeticOffsetShiftOutputSyntax.introduce.
Print Assumptions ArithmeticOffsetShiftOutputSyntax.input_equal.
