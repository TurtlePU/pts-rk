(** Four exponent steps absorb both binary constructor layers. These are
    deductions of EA, used for bounded construction rather than native estimates. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
  ArithmeticDigitBounds ArithmeticExponentLaws ArithmeticPairEnvelope ArithmeticCallEnvelope.
Module ArithmeticExponentialSlack.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition next_numeric G e : derives G (Le (next e) (Exp (Succ e))).
Proof.
  unfold next;eapply right_equality;[apply symmetry;apply arithmetic,exponent_successor|].
  apply ArithmeticAdditionOrder.monotone;apply ArithmeticExponentLaws.lower.
Defined.
Definition exponential_step G e : derives G (Le (Succ (Exp e)) (Exp (Succ e))).
Proof.
  eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
  eapply right_equality;[apply symmetry;apply arithmetic,exponent_successor|].
  apply ArithmeticAdditionOrder.monotone;[apply reflexive|apply ArithmeticDigitBounds.positive].
Defined.
Definition next_exponential G e : derives G (Le (next (Exp e)) (Exp (Succ (Succ e)))).
Proof.
  unfold next;eapply right_equality;[apply symmetry;apply arithmetic,exponent_successor|].
  apply ArithmeticAdditionOrder.monotone;apply exponential_step.
Defined.
Definition binary_exponential G e : derives G (Le (level 2 (Exp e)) (Exp (Succ (Succ (Succ (Succ e)))))).
Proof.
  eapply transitive;[apply next_monotone,next_exponential|apply next_exponential].
Defined.
End ArithmeticExponentialSlack.
Print Assumptions ArithmeticExponentialSlack.next_numeric.
Print Assumptions ArithmeticExponentialSlack.binary_exponential.
