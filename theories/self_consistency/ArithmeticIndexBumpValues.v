(** Numeric insertion laws needed by annotated substitution naturality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticIndexBump.
Module ArithmeticIndexBumpValues.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticIndexBump.ArithmeticIndexBump.
Definition growth G k i a (H:derives G (bump k i a)) : derives G (Le i a).
Proof.
  eapply or_elim;[exact H| |].
  - eapply right_equality;[apply symmetry;eapply and_right;apply here|apply reflexive].
  - eapply right_equality;[apply symmetry;eapply and_right;apply here|apply successor_right;apply reflexive].
Defined.
Definition unique G k i a b (HA:derives G (bump k i a)) (HB:derives G (bump k i b)) : derives G (Eq a b).
Proof.
  eapply or_elim;[exact HA| |].
  - eapply ArithmeticEquality.transitivity;[eapply and_right;apply here|apply symmetry].
    eapply below_value;[eapply and_left;apply here|apply under;exact HB].
  - eapply ArithmeticEquality.transitivity;[eapply and_right;apply here|apply symmetry].
    eapply above_value;[eapply and_left;apply here|apply under;exact HB].
Defined.
Definition successor_square G k i a b (HA:derives G (bump k i a))
  (HB:derives G (bump (Succ k) (Succ i) b)) : derives G (Eq b (Succ a)).
Proof.
  eapply or_elim;[exact HA| |].
  - eapply ArithmeticEquality.transitivity.
    + eapply below_value;[apply successor_monotone;eapply and_left;apply here|apply under;exact HB].
    + apply successor,symmetry;eapply and_right;apply here.
  - eapply ArithmeticEquality.transitivity.
    + eapply above_value;[apply successor_monotone;eapply and_left;apply here|apply under;exact HB].
    + apply successor,symmetry;eapply and_right;apply here.
Defined.
End ArithmeticIndexBumpValues.
Print Assumptions ArithmeticIndexBumpValues.growth.
Print Assumptions ArithmeticIndexBumpValues.unique.
Print Assumptions ArithmeticIndexBumpValues.successor_square.
