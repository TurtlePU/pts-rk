(** The price after i edges from the one-node observation is bounded inside
    Elementary Arithmetic by 2^(3*2^i), including the factor of eight. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticOrderDeductions ArithmeticMultiplicationLaws
  ArithmeticMultiplicationOrder ArithmeticProductComparison ArithmeticExponentLaws.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.

Definition three := Succ (Succ (Succ Zero)).
Definition scale x := Mul (Exp three) x.
Definition price x := Mul (scale x) x.
Definition envelope i := Exp (Mul three (Exp i)).

Definition start G : derives G (Le (scale (Succ Zero)) (envelope Zero)).
Proof.
  unfold scale, envelope.
  eapply left_equality; [apply symmetry, ArithmeticMultiplicationLaws.one_right|].
  eapply right_equality; [apply symmetry, exponential|apply reflexive].
  eapply ArithmeticEquality.transitivity.
  - apply multiplication_right, arithmetic, exponent_zero.
  - apply ArithmeticMultiplicationLaws.one_right.
Defined.

Definition square G i : derives G (Eq (envelope (Succ i)) (Mul (envelope i) (envelope i))).
Proof.
  unfold envelope. eapply ArithmeticEquality.transitivity; [apply exponential|apply ArithmeticExponentLaws.sum].
  eapply ArithmeticEquality.transitivity; [apply multiplication_right, arithmetic, exponent_successor|].
  apply ArithmeticMultiplicationLaws.distribute_right.
Defined.

Definition scale_price G k : derives G (Eq (scale (price k)) (Mul (scale k) (scale k))).
Proof.
  unfold price, scale. eapply ArithmeticEquality.transitivity.
  - apply multiplication_right, ArithmeticMultiplicationLaws.commutative.
  - apply symmetry, ArithmeticMultiplicationLaws.associative.
Defined.

Definition advance G i k j (K : derives G (Le (scale k) (envelope i)))
  (J : derives G (Le j (price k))) : derives G (Le (scale j) (envelope (Succ i))).
Proof.
  eapply ArithmeticOrderDeductions.transitive; [apply ArithmeticMultiplicationOrder.right_monotone; exact J|].
  eapply left_equality; [apply symmetry, scale_price|].
  eapply right_equality; [apply symmetry, square|].
  apply ArithmeticProductComparison.monotone; exact K.
Defined.

Print Assumptions start.
Print Assumptions advance.
