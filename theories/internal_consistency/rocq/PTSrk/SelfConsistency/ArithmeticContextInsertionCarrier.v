(** Fixed context carriers are measured in the original context and seed.
    Both the insertion query and raw target Context fit this one carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation
  ArithmeticExponentLaws ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticDigitBounds ArithmeticCallSyntax.
Module ArithmeticContextInsertionCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticContextInsertionBounds.ArithmeticContextInsertionBounds.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallSyntax.ArithmeticCallSyntax.
Definition source_bound G seed : derives G (Le seed (limit seed)).
Proof.
  eapply transitive;[apply extend_right|].
  eapply enlarge;[apply level_increases|].
  apply ArithmeticShiftEnvelopes.input_envelope,extend_left.
Defined.
Definition context_head G seed n D E (HN:derives G (Le n seed)) (HD:derives G (Le D seed))
  (HE:derives G (envelope (exponent seed D) E)) :
  derives G (Le (invoke Context [n;E]) (limit seed)).
Proof.
  eapply transitive;[apply (call_bound G (exponent seed seed) Context [n;E])|].
  - apply ArithmeticShiftEnvelopes.small.
  - split;[|split;[|exact tt]].
    + apply ArithmeticShiftEnvelopes.input_envelope;eapply transitive;[exact HN|apply extend_left].
    + eapply enlarge;[apply ArithmeticShiftEnvelopes.monotone;[apply reflexive|exact HD]|exact HE].
  - apply ArithmeticExponentLaws.monotone;apply (level_increases 2 G (level 3 (exponent seed seed))).
Defined.
End ArithmeticContextInsertionCarrier.
Print Assumptions ArithmeticContextInsertionCarrier.source_bound.
Print Assumptions ArithmeticContextInsertionCarrier.context_head.
