(** Actual EA equations for the original binary-pair codec, including its
    positive output and bit-length bound. The right child supplies a predecessor. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionAssociativity
  ArithmeticAdditionCancellation ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticExponentLaws.
Module ArithmeticSerializationLaws.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticAdditionAssociativity.ArithmeticAdditionAssociativity ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Definition value a d r:=Succ (Add (Add a a) (Mul (Exp (Succ d)) r)).
Definition length d e:=Succ (Add d e).
Definition equation G a d r : derives G (Eq (Add (value a d r) (Exp (Succ d)))
  (Add (Succ (Add a a)) (Mul (Exp (Succ d)) (Succ r)))).
Proof.
  unfold value;eapply ArithmeticEquality.transitivity;[apply left_successor|].
  eapply ArithmeticEquality.transitivity;[apply successor,associative|].
  eapply ArithmeticEquality.transitivity;[apply successor,addition_right,symmetry;apply arithmetic,multiplication_successor|].
  apply symmetry,left_successor.
Defined.
Definition positive G a d r : derives G (Le (Succ Zero) (value a d r)).
Proof. apply successor_monotone,zero. Defined.
Definition doubled G a d r : derives G (Eq (Succ (value a d r))
  (Add (Add (Succ a) (Succ a)) (Mul (Exp (Succ d)) r))).
Proof.
  unfold value;eapply ArithmeticEquality.transitivity;[apply symmetry,successor,left_successor|].
  eapply ArithmeticEquality.transitivity;[apply symmetry,left_successor|].
  apply addition_left,symmetry,double_successor.
Defined.
Definition product_twice G e r : derives G (Eq (Add (Add e e) (Mul e r)) (Mul e (Succ (Succ r)))).
Proof.
  apply symmetry;eapply ArithmeticEquality.transitivity;[apply arithmetic,multiplication_successor|].
  eapply ArithmeticEquality.transitivity;[apply addition_left;apply arithmetic,multiplication_successor|].
  eapply ArithmeticEquality.transitivity;[apply associative|apply ArithmeticAdditionOrder.commutative].
Defined.
Definition length_bound G a d b e r (HA:derives G (Le (Succ a) (Exp (Succ d))))
  (HB:derives G (Le (Succ b) (Exp (Succ e)))) (HE:derives G (Eq b (Succ r))) :
  derives G (Le (Succ (value a d r)) (Exp (Succ (length d e)))).
Proof.
  eapply left_equality;[apply symmetry,doubled|].
  eapply transitive.
  - apply ArithmeticAdditionOrder.left_monotone,ArithmeticAdditionOrder.monotone;exact HA.
  - eapply left_equality;[apply symmetry,product_twice|].
    eapply right_equality.
    + eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticExponentLaws.sum|].
      apply exponential;unfold length.
      eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor,left_successor].
    + apply ArithmeticMultiplicationOrder.right_monotone.
      eapply left_equality;[apply successor;exact HE|exact HB].
Defined.
End ArithmeticSerializationLaws.
Print Assumptions ArithmeticSerializationLaws.equation.
Print Assumptions ArithmeticSerializationLaws.length_bound.
