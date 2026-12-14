(** The literal application rule code leaves a cubic worker budget above
    the endpoint shared by both child proofs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticTreeCodes
 ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder
 ArithmeticProductComparison ArithmeticDigitBounds ArithmeticNumeralDeductions ArithmeticPairDeductions
 ArithmeticAdditionAssociativity.
Module ArithmeticTypedSourceApplicationReserve.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition square G a b:derives G (Le (Mul (Add a b) (Add a b)) (pair_term a b)).
Proof. unfold pair_term;eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition right_square G a b:derives G (Le (Mul b b) (pair_term a b)).
Proof. eapply transitive;[apply ArithmeticProductComparison.monotone;apply ArithmeticDigitBounds.extend_left|apply square]. Defined.
Definition rule G a b c d:derives G (Le (numeral 4096) (pair_term a (pair_term b (pair_term c d)))).
Proof.
 assert (B:derives G (Le (numeral 64) (pair_term b (pair_term c d)))).
 { eapply transitive;[|apply right_square].
   eapply left_equality;[apply (ArithmeticNumeralDeductions.multiply 8 8)|].
   apply ArithmeticProductComparison.monotone;eapply transitive;[apply (ArithmeticNumeralDeductions.order 32 8);lia|apply ArithmeticPairDeductions.tag_bound|
    apply (ArithmeticNumeralDeductions.order 32 8);lia|apply ArithmeticPairDeductions.tag_bound]. }
 eapply transitive;[|apply right_square].
 eapply left_equality;[apply (ArithmeticNumeralDeductions.multiply 64 64)|apply ArithmeticProductComparison.monotone;exact B].
Defined.
Definition cube x:=Mul x (Mul x x).
Definition reserve r d:=Mul (numeral 2048) (cube (Add r d)).
Definition grows G x:derives G (Le x (cube x)).
Proof. eapply transitive;[apply ArithmeticPairDeductions.square_lower|apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticPairDeductions.square_lower]. Defined.
Theorem parent G j r d c (E:derives G (Eq (pair_term j (pair_term r d)) c)) (R:derives G (Le (numeral 4096) r)):
 derives G (Le (Add d (reserve r d)) c).
Proof.
 pose (x:=Add r d).
 assert (B:derives G (Le (numeral 4096) x)) by (eapply transitive;[exact R|apply ArithmeticAdditionCancellation.extend_right]).
 assert (L:derives G (Le d (reserve r d))).
 { eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;[apply grows|]].
   unfold reserve;fold x;eapply left_equality;[eapply transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right]|].
   apply ArithmeticProductComparison.left_monotone;exact (ArithmeticNumeralDeductions.order 2048 1 ltac:(lia) G). }
 eapply right_equality;[exact E|].
 eapply transitive;[eapply ArithmeticAdditionOrder.left_monotone;exact L|].
 unfold reserve;fold x;eapply left_equality;[apply ArithmeticMultiplicationLaws.distribute_left|].
 eapply left_equality;[apply multiplication_left,symmetry;apply (ArithmeticNumeralDeductions.add 2048 2048)|].
 eapply transitive;[apply ArithmeticProductComparison.left_monotone;exact B|].
 unfold cube;eapply left_equality;[apply ArithmeticMultiplicationLaws.associative|].
 eapply transitive;[apply ArithmeticProductComparison.monotone;apply square|apply right_square].
Defined.
End ArithmeticTypedSourceApplicationReserve.
Print Assumptions ArithmeticTypedSourceApplicationReserve.parent.
