(** Pay the changed typing height from the physical source node, even
    when both height estimates descend through the same premise. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationDepth Require Margin Recurrence.
From ManuscriptFormationHeight Require Depth.
From ManuscriptStandaloneWeak Require Site Input Endpoint.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticAdditionCancellation
 ArithmeticAdditionOrder ArithmeticTreeDeductions ArithmeticDigitBounds ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Theorem parent G j r ps i k p q (a:env) c
  (decl_slot:nth_error ps i=Some p)(old_slot:nth_error ps k=Some q)
  (decl_paid:derives G(Le(a 8)p))(old_paid:derives G(Le(a 12)q))
  (physical:derives G(Eq(pair_term j(pair_term r(codes ps)))c)):
  derives G(Le(Site.height a)c).
Proof.
  pose(list:=codes ps);pose(mid:=pair_term r list).
  assert(in_list:forall t index, nth_error ps index=Some t -> derives G(Le t list)).
  { intros t index at_slot. eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact(Margin.list_margin G ps index t at_slot)]. }
  pose(left:=transitive _ _ _ _ decl_paid (in_list _ _ decl_slot)).
  pose(right:=transitive _ _ _ _ old_paid (in_list _ _ old_slot)).
  pose(pad:=ArithmeticPairDeductions.right_bound G r list).
  apply(right_equality _ _ _ _ physical).
  eapply transitive;[|exact(Margin.square_right G mid j mid (reflexive _ _))].
  assert(floor:derives G(Le(numeral 3)mid)).
  { eapply transitive;[|exact(ArithmeticPairDeductions.tag_bound G r list)]. apply ArithmeticTreeDeductions.numeral_order;lia. }
  eapply transitive;[|exact(Recurrence.triple G mid floor)].
  eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
  apply ArithmeticAdditionOrder.monotone.
  - exact(transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ left)pad).
  - exact(transitive _ _ _ _ right (ArithmeticCallBounds.forget_successor _ _ _ pad)).
Qed.

Theorem from_typing G W R V H a j r ps i k p q c
  (raw:derives G(model W R(Succ W)))(measures:derives G(Depth.model V H))
  (source:Input.source G W R V H a)
  (decl_slot:nth_error ps i=Some p)(old_slot:nth_error ps k=Some q)
  (decl_paid:derives G(Le(a 8)p))(old_paid:derives G(Le(a 12)q))
  (physical:derives G(Eq(pair_term j(pair_term r(codes ps)))c)):
  derives G(And(Endpoint.result W V a)(Le(Site.height a)c)).
Proof.
  apply and_intro.
  - exact(Endpoint.from_typing G W R V H a raw measures source).
  - exact(parent G j r ps i k p q a c decl_slot old_slot decl_paid old_paid physical).
Qed.
Print Assumptions parent.
Print Assumptions from_typing.
