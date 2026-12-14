(** Larger literal tags and six exponent steps suffice for normal readback
    scripts, including their atomic wrapper. All bounds are actual EA deductions. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticTreeCodes
  ArithmeticNumeralDeductions ArithmeticNumeralExponent ArithmeticExponentLaws ArithmeticNumericEnvelopes ArithmeticNumericSlack
  ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCallBounds ArithmeticExponentialSlack.
Module ArithmeticQuoteSlack.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticCallBounds.ArithmeticCallBounds.
Definition six_plus G e : derives G (Eq (Add e (numeral 6)) (Succ (Succ (Succ (Succ (Succ (Succ e))))))).
Proof.
  do 6 (eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor]).
  apply arithmetic,addition_zero.
Defined.
Definition ambient_six_gap G n m (H:derives G (Le (Succ n) m)) :
  derives G (Le (Succ (Succ (Succ (Succ (Succ (Succ (ambient n))))))) (ambient m)).
Proof.
  eapply transitive;[|apply ArithmeticNumericSlack.ambient_monotone;exact H].
  eapply left_equality;[apply six_plus|].
  eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
  apply ArithmeticAdditionOrder.right_monotone;apply ArithmeticNumeralDeductions.order;lia.
Defined.
Definition three_layers G e : derives G (Le (level 3 (Exp e)) (Exp (Succ (Succ (Succ (Succ (Succ (Succ e)))))))).
Proof.
  eapply transitive;[apply next_monotone,ArithmeticExponentialSlack.binary_exponential|apply ArithmeticExponentialSlack.next_exponential].
Defined.
Definition literal G e n (HN:n<=32) (HE:derives G (Le (numeral 6) e)) : derives G (envelope e (numeral n)).
Proof.
  eapply enlarge;[exact HE|].
  unfold envelope;eapply left_equality;[apply symmetry,ArithmeticNumeralDeductions.add|].
  eapply right_equality;[apply symmetry;exact (ArithmeticNumeralExponent.power 6 G)|].
  apply ArithmeticNumeralDeductions.order;change (n+16<=64);lia.
Defined.
Definition base_small G t : derives G (Le (numeral 6) (Exp (ambient t))).
Proof.
  eapply transitive;[|apply forget_successor,ArithmeticExponentLaws.lower].
  eapply transitive;[|apply ambient_lower].
  eapply transitive;[|apply ArithmeticAdditionOrder.left_monotone,ArithmeticOrderDeductions.zero].
  eapply right_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|].
  apply ArithmeticNumeralDeductions.order;lia.
Defined.
End ArithmeticQuoteSlack.
Print Assumptions ArithmeticQuoteSlack.ambient_six_gap.
Print Assumptions ArithmeticQuoteSlack.literal.
Print Assumptions ArithmeticQuoteSlack.base_small.
