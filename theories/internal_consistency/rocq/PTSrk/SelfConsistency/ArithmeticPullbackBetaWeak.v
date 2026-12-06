(** Construct the real beta step required at the source of pullback from the existing substitution certificate. Scope of the beta result and all descriptor/query bounds are proved internally; then export into the fixed common normal-step model. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedSubstitutionSetup ArithmeticCountedSubstitutionModels ArithmeticStandardBetaReady ArithmeticBetaPrefix ArithmeticScopeCarrier ArithmeticModelCarrier ArithmeticStandardExtensionSetup ArithmeticStandardExtensionBounds ArithmeticStandardBetaBounds ArithmeticCountedModelBounds ArithmeticPullbackBounds ArithmeticPullbackExport ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticNormalStepProgram ArithmeticNormalStepConstructors ArithmeticStepBridgeBounds.
Module ArithmeticPullbackBetaWeak.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedSubstitutionSetup.ArithmeticCountedSubstitutionSetup.

Definition weak G P n ann body arg a (HM:derives G (conditions P))
 (CR:derives G (Le (raw_source_bound P) (common_bound P)))
 (CS:derives G (Le (ArithmeticScopeCarrier.scope_limit (sub_bound P)) (common_bound P)))
 (HA:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [n;ann]))
 (HB:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [Succ n;body]))
 (HU:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [n;arg]))
 (HS:derives G (fact (sub_table P) (Succ (sub_bound P)) Substitute [Zero;arg;body;a]))
 (CA:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.AShape [atom TSort]) (normal_bound P)))
 (CN:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.NShape [ArithmeticBetaPrefix.filler]) (normal_bound P)))
 (CW:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;ArithmeticBetaPrefix.redex ann body arg;ArithmeticBetaPrefix.marker;a]) (normal_bound P))) :
 derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.WeakTarget [n;ArithmeticBetaPrefix.redex ann body arg;ArithmeticBetaPrefix.marker;a]).
Proof. eapply ArithmeticBetaPrefix.weak;
 [exact (common_normal G P HM)|exact CA|exact CN| | | | | |exact CW].
 - exact (ArithmeticStandardBetaReady.raw_to_common G P Scope [n;ann] HM CR HA).
 - exact (ArithmeticStandardBetaReady.raw_to_common G P Scope [Succ n;body] HM CR HB).
 - exact (ArithmeticStandardBetaReady.raw_to_common G P Scope [n;arg] HM CR HU).
 - exact (ArithmeticModelCarrier.original_fact G (sub_bound P) (common_bound P) (sub_table P) (common_table P) Substitute [Zero;arg;body;a]
   (ArithmeticScopeCarrier.carrier_bound G _ _ CS) (ArithmeticCountedSubstitutionModels.sub_model G P HM) (common_original G P HM) HS).
 - exact (ArithmeticStandardBetaReady.output_scope G P n body arg a HM CR CS HB HU HS).
Defined.
Definition fixed G B R N H S f g n ann body arg a
 (HM:derives G (ArithmeticStandardExtensionSetup.models B R N H S f g))
 (HA:derives G (fact (f 0) (Succ (ArithmeticCountedModelBounds.raw B)) Scope [n;ann]))
 (HB:derives G (fact (f 0) (Succ (ArithmeticCountedModelBounds.raw B)) Scope [Succ n;body]))
 (HU:derives G (fact (f 0) (Succ (ArithmeticCountedModelBounds.raw B)) Scope [n;arg]))
 (HS:derives G (fact (f 5) (Succ (ArithmeticCountedModelBounds.sub B)) Substitute [Zero;arg;body;a]))
 (BN:derives G (Le n B)) (BA:derives G (Le ann B)) (BB:derives G (Le body B)) (BU:derives G (Le arg B)) :
 derives G (ArithmeticNormalizedFacts.fact (g 4) (Succ (ArithmeticStandardExtensionBounds.final_normal B)) ArithmeticNormalizedProgram.WeakTarget [n;ArithmeticBetaPrefix.redex ann body arg;ArithmeticBetaPrefix.marker;a]).
Proof.
 eapply (weak G (ArithmeticStandardExtensionSetup.instance B R N H S f g) n ann body arg a);
 [exact (ArithmeticStandardExtensionSetup.counted_ready G B R N H S f g HM)|apply ArithmeticStandardExtensionBounds.common_raw|apply ArithmeticStandardExtensionBounds.common_scopes|exact HA|exact HB|exact HU|exact HS|apply ArithmeticStandardExtensionBounds.atomic_shape_bound|apply ArithmeticStandardExtensionBounds.normal_shape_bound|].
 eapply ArithmeticStandardBetaBounds.weak_bound;[exact BN|exact BA|exact BB|exact BU|].
 apply reflects;exact (field_bound G (f 5) (Succ (ArithmeticCountedModelBounds.sub B)) Substitute [Zero;arg;body;a] 3 HS).
Defined.
Definition normal_step G B R N H S f g C U V L E h k Q n ann body arg a
 (MB:derives G (ArithmeticStandardExtensionSetup.models B R N H S f g))
 (MC:derives G (ArithmeticStandardExtensionSetup.models C U V L E h k))
 (BC:derives G (Le (ArithmeticPullbackBounds.seed B) C))
 (MQ:derives G (ArithmeticNormalStepProgram.model C V (Succ C) Q))
 (HA:derives G (fact (f 0) (Succ (ArithmeticCountedModelBounds.raw B)) Scope [n;ann]))
 (HB:derives G (fact (f 0) (Succ (ArithmeticCountedModelBounds.raw B)) Scope [Succ n;body]))
 (HU:derives G (fact (f 0) (Succ (ArithmeticCountedModelBounds.raw B)) Scope [n;arg]))
 (HS:derives G (fact (f 5) (Succ (ArithmeticCountedModelBounds.sub B)) Substitute [Zero;arg;body;a]))
 (BN:derives G (Le n B)) (BA:derives G (Le ann B)) (BB:derives G (Le body B)) (BU:derives G (Le arg B)) :
 derives G (ArithmeticNormalStepProgram.fact C Q ArithmeticNormalStepProgram.Step [n;ArithmeticBetaPrefix.redex ann body arg;a]).
Proof.
 pose proof (fixed G B R N H S f g n ann body arg a MB HA HB HU HS BN BA BB BU) as HW.
 pose proof (ArithmeticPullbackExport.weak G B R N H S f g C U V L E h k n (ArithmeticBetaPrefix.redex ann body arg) ArithmeticBetaPrefix.marker a MB MC BC HW) as HH.
 eapply ArithmeticNormalStepConstructors.weak;[exact MQ|exact HH| |].
 - apply reflects;exact (field_bound G V (Succ C) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;ArithmeticBetaPrefix.redex ann body arg;ArithmeticBetaPrefix.marker;a] 2 HH).
 - exact (ArithmeticStepBridgeBounds.weak_bound G C V n (ArithmeticBetaPrefix.redex ann body arg) ArithmeticBetaPrefix.marker a HH).
Defined.

End ArithmeticPullbackBetaWeak.
