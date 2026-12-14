(** Fixed carrier inclusions and original offset scopes for numerical insertion/substitution transport. No model restriction is assumed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticInterchangeCarrier ArithmeticOffsetShiftEnvelopes ArithmeticOffsetScope ArithmeticRawSubstitutionStatic ArithmeticScopeCarrier ArithmeticSubstitutionTransportCarrier ArithmeticModelCarrier.
Module ArithmeticOffsetSubstitutionCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.

Definition source_to_offset G P (HM:derives G (conditions P)) : derives G (Le (source_bound P) (offset_bound P)).
Proof. eapply transitive;[apply ArithmeticOffsetShiftEnvelopes.carrier_bound|exact (offset_capacity G P HM)]. Defined.
Definition offset_to_raw G P (HM:derives G (conditions P)) : derives G (Le (offset_bound P) (raw_source_bound P)).
Proof. exact (ArithmeticInterchangeCarrier.carrier_bound G _ _ (ArithmeticOffsetShiftCoherenceSetup.completion_capacity G (coherence P) (coherence_conditions G P HM))). Defined.
Definition source_to_raw G P (HM:derives G (conditions P)) : derives G (Le (source_bound P) (raw_source_bound P)).
Proof. exact (transitive G _ _ _ (source_to_offset G P HM) (offset_to_raw G P HM)). Defined.
Definition raw_to_compact G P (HM:derives G (conditions P)) : derives G (Le (raw_source_bound P) (compact_bound P)).
Proof. exact (ArithmeticRawSubstitutionStatic.source_to_target G (raw P) (raw_static G P HM)). Defined.
Definition compact_to_scope G P (HM:derives G (conditions P)) : derives G (Le (compact_bound P) (scope_bound P)).
Proof. exact (ArithmeticScopeCarrier.carrier_bound G _ _ (scope_capacity G P HM)). Defined.
Definition scope_to_shift G P (HM:derives G (conditions P)) : derives G (Le (scope_bound P) (shift_bound P)).
Proof. eapply transitive;[apply ArithmeticShiftEnvelopes.carrier_bound|exact (shift_capacity G P HM)]. Defined.
Definition shift_to_target G P (HM:derives G (conditions P)) : derives G (Le (shift_bound P) (target_bound P)).
Proof. exact (ArithmeticSubstitutionTransportCarrier.target_capacity G _ _ (target_capacity G P HM)). Defined.
Definition raw_to_scope G P (HM:derives G (conditions P)) : derives G (Le (raw_source_bound P) (scope_bound P)).
Proof. exact (transitive G _ _ _ (raw_to_compact G P HM) (compact_to_scope G P HM)). Defined.
Definition raw_to_shift G P (HM:derives G (conditions P)) : derives G (Le (raw_source_bound P) (shift_bound P)).
Proof. exact (transitive G _ _ _ (raw_to_scope G P HM) (scope_to_shift G P HM)). Defined.
Definition source_to_target G P (HM:derives G (conditions P)) : derives G (Le (source_bound P) (target_bound P)).
Proof. eapply transitive;[exact (source_to_raw G P HM)|]. eapply transitive;[exact (raw_to_shift G P HM)|exact (shift_to_target G P HM)]. Defined.
Definition source_fact G P op xs (HM:derives G (conditions P))
 (HF:derives G (fact (source_table P) (Succ (source_bound P)) op xs)) : derives G (fact (target_table P) (Succ (target_bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (source_to_target G P HM) (source_model G P HM) (target_model G P HM) HF). Defined.
Definition compact_fact G P op xs (HM:derives G (conditions P))
 (HF:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) op xs)) : derives G (fact (compact_table P) (Succ (compact_bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (raw_to_compact G P HM) (raw_source_model G P HM) (compact_model G P HM) HF). Defined.
Definition scope_fact G P op xs (HM:derives G (conditions P))
 (HF:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) op xs)) : derives G (fact (scope_table P) (Succ (scope_bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (raw_to_scope G P HM) (raw_source_model G P HM) (scope_model G P HM) HF). Defined.
Definition shift_fact G P op xs (HM:derives G (conditions P))
 (HF:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) op xs)) : derives G (fact (shift_table P) (Succ (shift_bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (raw_to_shift G P HM) (raw_source_model G P HM) (shift_model G P HM) HF). Defined.
Definition offset_scope G P n k d t u (HM:derives G (conditions P))
 (HD:derives G (Le d (source_bound P))) (HK:derives G (Le k n))
 (HS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;t]))
 (HF:derives G (ArithmeticOffsetShiftCoherenceSetup.renamed (coherence P) k d t u)) :
 derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [Add n d;u]).
Proof. exact (ArithmeticOffsetScope.scope_offset G (coherence P) (source_bound P) (source_table P) n k d t u
 (coherence_conditions G P HM) (source_model G P HM) (offset_capacity G P HM) (offset_scope_capacity G P HM) HD HK HS HF). Defined.
Definition body_scope G P n k d t h (HM:derives G (conditions P))
 (HD:derives G (Le d (source_bound P))) (HK:derives G (Le k n))
 (HS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;t]))
 (HF:derives G (ArithmeticOffsetShiftCoherenceSetup.renamed (coherence P) (Succ k) d t h)) :
 derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [Succ (Add n d);h]).
Proof. eapply two_equal;[apply left_successor|apply eq_reflexivity|].
 exact (offset_scope G P (Succ n) (Succ k) d t h HM HD (successor_monotone G k n HK) HS HF). Defined.

End ArithmeticOffsetSubstitutionCarrier.
