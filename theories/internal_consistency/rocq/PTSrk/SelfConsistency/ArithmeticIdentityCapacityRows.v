(** The literal supplied tower pays the syntax-computed identity capacity. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions ArithmeticProductComparison ArithmeticMultiplicationOrder ArithmeticMultiplicationLaws ArithmeticNumeralDeductions
  ArithmeticTreeCodes ArithmeticBoundedDigits ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticTowerFixedIteration
  ArithmeticTermTowerBounds ArithmeticEnvironmentBuilderBounds ArithmeticIdentityCapacity.
Module ArithmeticIdentityCapacityRows.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticTowerSyntax.ArithmeticTowerSyntax
  ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax ArithmeticTowerFixedIteration.ArithmeticTowerFixedIteration
  ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticEnvironmentBuilderBounds.ArithmeticEnvironmentBuilderBounds
  ArithmeticIdentityCapacity.ArithmeticIdentityCapacity.
Definition address_equal G i j (HE:derives G (Eq i j)) : derives G (Eq (address i) (address j)).
Proof. apply multiplication_right,successor,HE. Defined.
Definition address_monotone G i j (HI:derives G (Le i j)) : derives G (Le (address i) (address j)).
Proof. apply ArithmeticMultiplicationOrder.right_monotone,successor_monotone,HI. Defined.
Definition address_source G i : derives G (Le i (address i)).
Proof.
  eapply transitive;[apply successor_right,reflexive|].
  eapply left_equality.
  - eapply transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right].
  - apply ArithmeticProductComparison.left_monotone.
    change (derives G (Le (numeral 1) (numeral stride)));apply ArithmeticNumeralDeductions.order;vm_compute;lia.
Defined.
Definition address_advance G i : derives G (Eq (address (Succ i)) (advance stride (address i))).
Proof. eapply transitivity;[apply address_successor|apply symmetry,advance_add]. Defined.
Definition initial_capacity G h M b T i B (HS:derives G (segment h M b T))
  (HI:derives G (Le (address i) h)) (HE:derives G (Eq i Zero)) (HD:derives G (entry T b i B)) :
  derives G (Le (limit Zero) B).
Proof.
  assert (HA:derives G (Eq (address i) (numeral stride))) by
    (eapply transitivity;[apply address_equal;exact HE|apply address_zero]).
  assert (HV:derives G (Eq B (iterate stride two))) by
    (eapply from_zero;[exact HS|eapply left_equality;[exact HA|exact HI]|
      eapply digit_index;[exact HA|exact HD]]).
  eapply right_equality;[apply symmetry;exact HV|apply initial_bound].
Defined.
Definition successor_capacity G h M b T i j A B (HS:derives G (segment h M b T))
  (HI:derives G (Le (address i) h)) (HE:derives G (Eq i (Succ j)))
  (HA:derives G (entry T b j A)) (HB:derives G (entry T b i B)) : derives G (Le (limit A) B).
Proof.
  assert (HEQ:derives G (Eq (address i) (advance stride (address j)))) by
    (eapply transitivity;[apply address_equal;exact HE|apply address_advance]).
  assert (HV:derives G (Eq B (iterate stride A))) by
    (eapply repeated;[exact HS|eapply left_equality;[exact HEQ|exact HI]|
      eapply digit_index;[exact HEQ|exact HB]|exact HA]).
  eapply right_equality;[apply symmetry;exact HV|apply builder_bound].
Defined.
End ArithmeticIdentityCapacityRows.
Print Assumptions ArithmeticIdentityCapacityRows.initial_capacity.
Print Assumptions ArithmeticIdentityCapacityRows.successor_capacity.
