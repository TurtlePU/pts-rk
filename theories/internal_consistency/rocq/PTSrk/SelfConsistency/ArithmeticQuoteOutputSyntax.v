(** Bounded identity-readback witness, retaining the literal script code,
    its source-dependent envelope and its actual auxiliary fact. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDigitSubstitution
  ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticCheckerFacts
  ArithmeticNormalizedProgram ArithmeticReadbackFunctionSyntax ArithmeticQuoteEnvelopes.
Module ArithmeticQuoteOutputSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax ArithmeticQuoteEnvelopes.ArithmeticQuoteEnvelopes.
Definition certificate normal Z U n t:=BEx (Exp (exponent normal t))
  (And (envelope (exponent normal (shift_term t)) (Var 0))
    (fact (shift_term U) (Succ (shift_term Z)) (slot (op normal)) [shift_term n;shift_term t;Var 0;shift_term t])).
Lemma certificate_bounded normal Z U n t : bounded (certificate normal Z U n t).
Proof. apply bounded_ex,bounded_and;[constructor|apply fact_bounded]. Qed.
Lemma certificate_rename normal Z U n t f : rename_formula f (certificate normal Z U n t)=
  certificate normal (rename_term f Z) (rename_term f U) (rename_term f n) (rename_term f t).
Proof.
  unfold certificate,BEx;cbn [rename_formula rename_term];rewrite ?exponent_rename,?envelope_rename,?fact_rename,?rename_shift;
  cbn [map rename_term lift_rename];rewrite ?exponent_rename,?rename_shift;reflexivity.
Qed.
Lemma certificate_subst normal Z U n t f : subst_formula f (certificate normal Z U n t)=
  certificate normal (subst_term f Z) (subst_term f U) (subst_term f n) (subst_term f t).
Proof.
  unfold certificate,BEx;cbn [subst_formula subst_term];rewrite ?exponent_subst,?ArithmeticNaturalTotality.envelope_subst,?fact_subst,?lift_shift;
  cbn [map subst_term lift_subst];rewrite ?exponent_subst,?lift_shift;reflexivity.
Qed.
Definition introduce G normal Z U n t d (HD:derives G (envelope (exponent normal t) d))
  (HF:derives G (fact U (Succ Z) (slot (op normal)) [n;t;d;t])) : derives G (certificate normal Z U n t).
Proof.
  apply (ex_intro _ _ d).
  cbn [inst subst_formula subst_term replace_zero];rewrite ArithmeticNaturalTotality.envelope_subst,fact_subst;
    cbn [map subst_term replace_zero];rewrite !exponent_subst,!instantiate_shift_term.
  apply and_intro;[|apply and_intro;assumption].
  eapply transitive;[apply extend_right|exact HD].
Defined.
Definition input_equal G normal Z U n t s (E:derives G (Eq t s)) (H:derives G (certificate normal Z U n t)) :
  derives G (certificate normal Z U n s).
Proof.
  pose proof (eq_subst G t s (certificate normal (shift_term Z) (shift_term U) (shift_term n) (Var 0))) as D.
  unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
  exact (D E H).
Defined.
End ArithmeticQuoteOutputSyntax.
Print Assumptions ArithmeticQuoteOutputSyntax.introduce.
Print Assumptions ArithmeticQuoteOutputSyntax.input_equal.
