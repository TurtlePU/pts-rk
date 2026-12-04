(** The old grade numeral pays for the actual unchanged sort image.
    Both k and Succ k are allowed from the same crossing count. *)
From Stdlib Require Import Lists.List Lia.
From ManuscriptCutOffset Require Bank Actions.
From ManuscriptFormationGraph Require CutSpine.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier
 ArithmeticOffsetShiftConstructors ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftEnvelopes ArithmeticShiftEnvelopes
 ArithmeticModelCarrier ArithmeticScopeCarrier ArithmeticPairDeductions ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticDiscreteOrder
 ArithmeticNumeralDeductions ArithmeticTreeCodes ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation sort c:=(unary TSort c).
Local Abbreviation ready:=ArithmeticOffsetSubstitutionSetup.conditions.
Lemma size G W R c i (num:derives G(fact R(Succ W)Natural[c;i])):derives G(Le(sort c)(Bank.source W)).
Proof.
 pose(head:=ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ num)).
 pose(code:=ArithmeticDiscreteOrder.reflects _ _ _(field_bound G R(Succ W)Natural[c;i]0 num)).
 assert(tag:derives G(Le(atom TSort) W)).
 { eapply transitive;[|exact head];eapply transitive;[|apply ArithmeticPairDeductions.tag_bound].
   apply ArithmeticNumeralDeductions.order;vm_compute;lia. }
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact tag|].
 eapply transitive;[exact code|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound].
Qed.
Theorem action G e v k d c i
 (raw:derives G(model(e 1)(e 2)(Succ(e 1))))(bank:derives G(ready(Actions.small e v)))
 (table:derives G(Actions.physical e))(room:derives G(Le(Bank.images(e 1))(e 19)))
 (crossing:derives G(Le k(Succ(e 1))))(amount:derives G(Le d(e 1)))
 (num:derives G(fact(e 2)(Succ(e 1))Natural[c;i])):
 derives G(CutSpine.act_term false e k d(sort c)(sort c)).
Proof.
 pose(W:=e 1);pose(P:=Actions.small e v);pose(B:=Bank.source W).
 pose(wb:=ArithmeticScopeCarrier.carrier_bound G W B(reflexive _ _)).
 pose(step:=ArithmeticStructuralCallBounds.next_bound G ArithmeticBinaryConstructors.LamNode Scope W W).
 pose(ki:=transitive _ _ _ _ crossing step);pose(di:=transitive _ _ _ _ amount wb).
 pose(co:=ArithmeticOffsetSubstitutionSetup.coherence_conditions _ _ bank).
 pose(oi:=ArithmeticOffsetShiftCoherenceSetup.original_model _ _ co).
 pose(og:=ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ co).
 pose(bi:=ArithmeticOffsetSubstitutionCarrier.source_to_offset _ _ bank).
 pose(wn:=ArithmeticModelCarrier.original_fact G W(Bank.images W)(e 2)(v 1)Natural[c;i]
   (transitive _ _ _ _ wb bi)raw oi num).
 apply(Actions.write G e v k d _ _ bank table room).
 eapply (ArithmeticOffsetShiftConstructors.copy G false (Bank.images W)(Bank.images W)(v 1)(v 2) k d c i);
  [exact og|apply reflexive|exact wn|apply eq_reflexivity|].
 pose(st:=size _ _ _ _ _ num).
 apply ArithmeticOffsetShiftEnvelopes.call_bound;[exact ki|exact di|exact st|].
 apply ArithmeticShiftEnvelopes.field_envelope;eapply transitive;[exact st|apply ArithmeticAdditionCancellation.extend_right].
Qed.
Print Assumptions action.
