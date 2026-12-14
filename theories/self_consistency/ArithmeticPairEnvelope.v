(** Actual EA upper bounds for the ORIGINAL pairing operation. A padded
    exponential envelope composes through arbitrary tuple and call codes. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
  ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticAdditionCancellation
  ArithmeticProductComparison ArithmeticMultiplicationLaws ArithmeticExponentLaws ArithmeticCallBounds
  ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticPaddedPairBounds.
Module ArithmeticPairEnvelope.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticAdditionAssociativity.ArithmeticAdditionAssociativity ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticTreeCodes.ArithmeticTreeCodes
  ArithmeticPaddedPairBounds.ArithmeticPaddedPairBounds.
Definition swap_front G a b c : derives G (Eq (Add a (Add b c)) (Add b (Add a c))).
Proof.
  eapply ArithmeticEquality.transitivity;[apply symmetry,associative|].
  eapply ArithmeticEquality.transitivity;[apply addition_left,ArithmeticAdditionOrder.commutative|apply associative].
Defined.
Definition padded_equation G x y : derives G (Eq (Add (pair_term x y) (numeral 16))
  (Add (Add (Mul (Add x y) (Add x y)) x) (numeral 48))).
Proof.
  eapply ArithmeticEquality.transitivity;[apply padding_equation|].
  eapply ArithmeticEquality.transitivity.
  - apply addition_right;eapply ArithmeticEquality.transitivity;[apply swap_front|].
    apply addition_right;exact (ArithmeticNumeralDeductions.add 32 16 G).
  - apply symmetry,associative.
Defined.
Definition successor_padding G s : derives G (Eq (Add (Succ s) (numeral 15)) (Add s (numeral 16))).
Proof. eapply ArithmeticEquality.transitivity;[apply left_successor|apply symmetry;apply arithmetic,addition_successor]. Defined.
Definition pair_padding G x y : derives G (Le (Add (pair_term x y) (numeral 16))
  (Mul (Add (Add x y) (numeral 16)) (Add (Add x y) (numeral 16)))).
Proof.
  eapply left_equality;[apply symmetry,padded_equation|].
  eapply transitive with (t:=Add (Mul (Succ (Add x y)) (Succ (Add x y))) (Mul (numeral 15) (numeral 15))).
  - apply ArithmeticAdditionOrder.monotone.
    + eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,extend_right|].
      apply forget_successor,ArithmeticProductComparison.square_gap,reflexive.
    + eapply right_equality;[apply symmetry,ArithmeticNumeralDeductions.multiply|].
      apply ArithmeticNumeralDeductions.order;lia.
  - eapply right_equality;[apply multiplication;apply successor_padding|apply sum_squares].
Defined.
Definition common_sum G x y B (HX:derives G (Le (Add x (numeral 16)) B))
  (HY:derives G (Le (Add y (numeral 16)) B)) : derives G (Le (Add (Add x y) (numeral 16)) (Add B B)).
Proof.
  eapply left_equality;[apply symmetry,associative|].
  apply ArithmeticAdditionOrder.monotone;[eapply transitive;[apply extend_right|exact HX]|exact HY].
Defined.
Definition pair_common G x y B (HX:derives G (Le (Add x (numeral 16)) B))
  (HY:derives G (Le (Add y (numeral 16)) B)) :
  derives G (Le (Add (pair_term x y) (numeral 16)) (Mul (Add B B) (Add B B))).
Proof. eapply transitive;[apply pair_padding|].
  apply ArithmeticProductComparison.monotone;apply common_sum;assumption. Defined.
Definition next e:=Add (Succ e) (Succ e).
Definition envelope e t:=Le (Add t (numeral 16)) (Exp e).
Definition pair_envelope G e x y (HX:derives G (envelope e x)) (HY:derives G (envelope e y)) :
  derives G (envelope (next e) (pair_term x y)).
Proof.
  unfold envelope,next in *.
  eapply right_equality.
  - eapply ArithmeticEquality.transitivity.
    + apply multiplication;apply symmetry;apply arithmetic,exponent_successor.
    + apply symmetry,ArithmeticExponentLaws.sum.
  - apply pair_common;assumption.
Defined.
End ArithmeticPairEnvelope.
Print Assumptions ArithmeticPairEnvelope.pair_padding.
Print Assumptions ArithmeticPairEnvelope.pair_envelope.
