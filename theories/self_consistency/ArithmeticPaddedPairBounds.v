(** An actual EA square bound for the original binary numeral constructors.
    Padding by 16 absorbs the literal pair constant without changing the code. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionAssociativity
  ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticProductComparison ArithmeticMultiplicationLaws
  ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticPositiveCases ArithmeticNumeralDeductions.
Module ArithmeticPaddedPairBounds.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionAssociativity.ArithmeticAdditionAssociativity
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticTreeCodes.ArithmeticTreeCodes
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticPositiveCases.ArithmeticPositiveCases.
Definition sum_squares G s t : derives G (Le (Add (Mul s s) (Mul t t)) (Mul (Add s t) (Add s t))).
Proof.
  eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.distribute_right|].
  apply ArithmeticAdditionOrder.monotone.
  - apply ArithmeticProductComparison.left_monotone.
    apply extend_right.
  - apply ArithmeticProductComparison.left_monotone,extend_left.
Defined.
Definition padding_equation G b a c : derives G (Eq (Add (pair_term b a) c)
  (Add (Mul (Add b a) (Add b a)) (Add (numeral 32) (Add b c)))).
Proof.
  unfold pair_term.
  eapply ArithmeticEquality.transitivity;[apply associative|].
  eapply ArithmeticEquality.transitivity;[apply addition_left,ArithmeticAdditionOrder.commutative|apply associative].
Defined.
Definition tag_to_four G n a (H:n<=4) : derives G (Le (Add (numeral n) a) (Add a (numeral 4))).
Proof.
  eapply right_equality;[apply ArithmeticAdditionOrder.commutative|].
  apply ArithmeticAdditionOrder.left_monotone,ArithmeticNumeralDeductions.order,H.
Defined.
Definition constant_bound G n (H:n<=4) : derives G (Le (Add (numeral 32) (Add (numeral n) (numeral 16)))
  (Mul (numeral 12) (numeral 12))).
Proof.
  eapply left_equality.
  - apply symmetry;eapply ArithmeticEquality.transitivity;[apply addition_right,ArithmeticNumeralDeductions.add|apply ArithmeticNumeralDeductions.add].
  - eapply right_equality;[apply symmetry,ArithmeticNumeralDeductions.multiply|].
    apply ArithmeticNumeralDeductions.order;lia.
Defined.
Definition padding_sum G a : derives G (Eq (Add (Add a (numeral 4)) (numeral 12)) (Add a (numeral 16))).
Proof. eapply ArithmeticEquality.transitivity;[apply associative|apply addition_right;exact (ArithmeticNumeralDeductions.add 4 12 G)]. Defined.
Definition digit_padding G odd a : derives G (Le (Add (constructor odd a) (numeral 16))
  (Mul (Add a (numeral 16)) (Add a (numeral 16)))).
Proof.
  unfold constructor,unary,atom.
  eapply left_equality;[apply symmetry,padding_equation|].
  eapply transitive with (t:=Add (Mul (Add a (numeral 4)) (Add a (numeral 4))) (Mul (numeral 12) (numeral 12))).
  - apply ArithmeticAdditionOrder.monotone.
    + apply ArithmeticProductComparison.monotone;apply tag_to_four;destruct odd;cbn;lia.
    + apply constant_bound;destruct odd;cbn;lia.
  - eapply right_equality;[apply multiplication;apply padding_sum|apply sum_squares].
Defined.
End ArithmeticPaddedPairBounds.
Print Assumptions ArithmeticPaddedPairBounds.sum_squares.
Print Assumptions ArithmeticPaddedPairBounds.digit_padding.
