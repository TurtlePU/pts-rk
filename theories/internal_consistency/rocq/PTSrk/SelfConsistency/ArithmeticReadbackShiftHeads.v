(** New auxiliary readback heads fit one fixed target carrier. Certificate
    fields retain their original bounds; inserted term bounds come from Shift. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticCallBounds
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticModelCarrier ArithmeticRelativeModelCarrier
  ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticShiftOutputScope ArithmeticShiftTotality ArithmeticShiftOutputSyntax
  ArithmeticSubstitutionTransportCarrier ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds
  ArithmeticReadbackShiftSetup ArithmeticExponentLaws ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticStructuralCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackShiftCarrier.
Module ArithmeticReadbackShiftHeads.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup.
Import ArithmeticReadbackShiftCarrier.ArithmeticReadbackShiftCarrier ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.
Definition field_head G q P n a d b (H:derives G (conditions P))
  (HN:derives G (Le n (shift_bound P))) (HA:derives G (Le a (shift_bound P)))
  (HD:derives G (Le d (shift_bound P))) (HB:derives G (Le b (shift_bound P))) :
  derives G (Le (query (operation q) [n;a;d;b]) (out_aux_bound P)).
Proof.
  eapply transitive;[|exact (auxiliary_capacity G P H)].
  eapply transitive with (t:=query (operation q) [shift_bound P;shift_bound P;shift_bound P;shift_bound P]).
  - apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HN|apply pair_monotone;[exact HA|
      apply pair_monotone;[exact HD|apply pair_monotone;[exact HB|apply reflexive]]]]].
  - unfold auxiliary_limit;eapply transitive;[|apply extend_left].
    destruct q;cbn [operation].
    + apply extend_right.
    + eapply transitive;[apply extend_right|apply extend_left].
    + eapply transitive;[apply extend_left|apply extend_left].
Defined.
Definition root_head G q P n k t d v a b (H:derives G (conditions P))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot (operation q)) [n;t;d;v]))
  (HA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a]))
  (HB:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;v;b])) :
  derives G (Le (query (operation q) [Succ n;a;d;b]) (out_aux_bound P)).
Proof.
  eapply field_head;[exact H| | | |].
  - eapply transitive;[|exact (scope_shift_bound G P H)].
    exact (ArithmeticShiftOutputScope.successor_length G _ _ n t (old_scope G q false P n t d v H HF)).
  - apply reflects;exact (field_bound G _ _ Shift [k;t;a] 2 HA).
  - eapply transitive;[apply reflects;exact (field_bound G _ _ (slot (operation q)) [n;t;d;v] 2 HF)|exact (source_shift_bound G P H)].
  - apply reflects;exact (field_bound G _ _ Shift [k;v;b] 2 HB).
Defined.
End ArithmeticReadbackShiftHeads.
Print Assumptions ArithmeticReadbackShiftHeads.root_head.
