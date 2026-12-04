(** The funded induction index is the physical paired source proof. An
    actual argument in its premise list buys two squarings with padding. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTreeDeductions ArithmeticPairDeductions ArithmeticCallBounds
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticProductComparison ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition square x:=Mul x x.
Lemma list_margin G xs i p (at_i:nth_error xs i=Some p):derives G(Le(Add(numeral 32)p)(codes xs)).
Proof. revert i p at_i;induction xs as [|q qs ih];intros [|i] p at_i;try discriminate.
 - injection at_i as e;subst;cbn[codes];unfold pair_term.
   apply ArithmeticAdditionOrder.left_monotone,ArithmeticAdditionCancellation.extend_right.
 - eapply transitive;[exact(ih _ _ at_i)|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Qed.
Lemma square_right G x j r (h:derives G(Le x r)):derives G(Le(square x)(pair_term j r)).
Proof.
 pose(shift:=transitive _ _ _ _ h(ArithmeticDigitBounds.extend_left G j r)).
 unfold square,pair_term;eapply transitive;[apply ArithmeticProductComparison.monotone;exact shift|].
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right].
Qed.
Theorem parent G j r ps i p x (at_i:nth_error ps i=Some p)(le:derives G(Le x p)):
 derives G(Le(square(square(Add(numeral 32)x)))(pair_term j(pair_term r(codes ps)))).
Proof.
 apply square_right,square_right;eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact le|exact(list_margin _ _ _ _ at_i)].
Qed.
Print Assumptions parent.
