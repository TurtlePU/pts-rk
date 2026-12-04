(** The quadratic price absorbs all unchanged overhead and adds over the
    disjoint children of an application or a stored argument list. *)
From PTSrk.FiniteObservations Require Import ArithmeticEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticDigitBounds
 ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticMultiplicationOrder ArithmeticMultiplicationLaws.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Lemma unscale G k:derives G(Le k(scale k)).
Proof. apply ArithmeticDigitBounds.product_lower,ArithmeticDigitBounds.positive. Qed.
Lemma monotone G k n (le:derives G(Le k n)):derives G(Le(price k)(price n)).
Proof. apply ArithmeticProductComparison.monotone;[apply ArithmeticMultiplicationOrder.right_monotone|];exact le. Qed.
Lemma identity G k:derives G(Le k(price k)).
Proof. eapply transitive;[apply ArithmeticPairDeductions.square_lower|apply ArithmeticProductComparison.monotone;[apply unscale|apply reflexive]]. Qed.
Lemma add G h j:derives G(Le(Add(price h)(price j))(price(Add h j))).
Proof.
 eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.distribute_right|].
 apply ArithmeticAdditionOrder.monotone;apply ArithmeticProductComparison.monotone;
 first[apply reflexive|apply ArithmeticMultiplicationOrder.right_monotone;first[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]].
Qed.
Lemma combine G h j h' j' (L:derives G(Le h'(price h)))(R:derives G(Le j'(price j))):derives G(Le(Add h' j')(price(Add h j))).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.monotone;[exact L|exact R]|apply add]. Qed.
Lemma overhead G p k j (R:derives G(Le j(price k))):derives G(Le(Add p j)(price(Add p k))).
Proof. apply combine;[apply identity|exact R]. Qed.
Print Assumptions combine.
