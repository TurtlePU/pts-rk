(** A selected variable first constructs its target context, then enters
    the original operand at that new base height. Both calls decrease. *)
From ManuscriptFormationGraph Require CutState.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticMultiplicationOrder ArithmeticSuccessorDeductions ArithmeticAdditionAssociativity ArithmeticCallBounds.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition cut z q h:=Add z(Mul(Add(numeral 2)q)h).
Definition weak z h:=Add z h.
Lemma next G z q t:derives G(Eq(cut z q(Succ t))(Add(cut z q t)(Add(numeral 2)q))).
Proof. unfold cut;eapply ArithmeticEquality.transitivity;[apply ArithmeticEquality.addition_right,arithmetic,multiplication_successor|].
 apply ArithmeticEquality.symmetry,ArithmeticAdditionAssociativity.associative. Qed.
Lemma extra G q:derives G(Le(Succ q)(Add(numeral 2)q)).
Proof. eapply right_equality;[apply ArithmeticEquality.symmetry,ArithmeticSuccessorDeductions.left_successor|].
 apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticDigitBounds.extend_left. Qed.
Lemma donor G z q t h k (child:derives G(Le(Succ t)h))(base:derives G(Le k(cut z q t))):
 derives G(Le(Succ(weak k q))(cut z q h)).
Proof.
 eapply transitive;[|apply ArithmeticAdditionOrder.right_monotone,ArithmeticMultiplicationOrder.right_monotone;exact child].
 eapply right_equality;[apply ArithmeticEquality.symmetry,next|].
 eapply left_equality;[apply arithmetic,addition_successor|].
 apply ArithmeticAdditionOrder.monotone;[exact base|apply extra].
Qed.
Lemma descend G z q t h (child:derives G(Le(Succ t)h)):derives G(Le(Succ(cut z q t))(cut z q h)).
Proof. eapply transitive;[|exact(donor _ _ _ _ _ _ child(reflexive _ _))].
 apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticAdditionCancellation.extend_right. Qed.
Lemma weaken G z t h(child:derives G(Le(Succ t)h)):derives G(Le(Succ(weak z t))(weak z h)).
Proof. eapply left_equality;[apply arithmetic,addition_successor|].
 apply ArithmeticAdditionOrder.right_monotone,child. Qed.
Print Assumptions donor.
