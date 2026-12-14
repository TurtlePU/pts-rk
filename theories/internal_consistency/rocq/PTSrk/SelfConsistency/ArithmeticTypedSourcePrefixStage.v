(** A complete prefix extension across the constructed typing-shift stages. The parent and source checker bound all auxiliary heads. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSortRule ArithmeticTypingLocalConstructors ArithmeticNormalConstructors ArithmeticReadbackConstructors ArithmeticNumericConstructors ArithmeticNormalEnvironmentBounds.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceLeafPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBinderPackets ArithmeticTypedSourceProductGrade.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceLambda ArithmeticNormalLookupValues ArithmeticNaturalHeadRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticContextInsertionSyntax ArithmeticReadbackScopeSyntax ArithmeticModelCarrier ArithmeticTypedSourcePrefix ArithmeticTypingShiftSetup ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier ArithmeticTypingShiftHeads ArithmeticTypingShiftWitnesses ArithmeticTypingShift ArithmeticTypingShiftTransport ArithmeticInsertionConstructors ArithmeticShiftOutputSyntax ArithmeticLookupConstructors ArithmeticRelativeModelCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceWeakening ArithmeticLookupViews ArithmeticScopeSerialization ArithmeticContextSerialization ArithmeticSerializationBounds.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePrefixExtension ArithmeticContextInsertionBounds ArithmeticContextInsertionCarrier ArithmeticInsertionScopeSteps ArithmeticLookupShiftCarrier ArithmeticSubstitutionTransportCarrier ArithmeticReadbackShiftCarrier ArithmeticTypingShiftAllModels ArithmeticTypingShiftModelLimits ArithmeticTypingShiftModelSyntax.
Module ArithmeticTypedSourcePrefixStage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticTypedSourceLeafPackets.ArithmeticTypedSourceLeafPackets.
Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.

Import ArithmeticTypedSourcePrefix.ArithmeticTypedSourcePrefix.
Import ArithmeticTypedSourceWeakening.ArithmeticTypedSourceWeakening.
Theorem extend G W R F n C D A U d j g v (MR:derives G (model W R (Succ W))) (MF:derives G (S.conditions F))
 (PF:derives G (prefix W R (source F) n C D)) (N:derives G (nat_value (source F) g v))
 (B:derives G (body (source F) n D A (sort g) U d j)) (BW:derives G (Le W (S.src_bound F))):
 derives G (prefix W R (target F) (Succ n) (ext C A) (ext D U)).
Proof.
 pose proof (normal_typed _ _ _ _ _ _ _ _ _ B) as TU.
 pose proof (ArithmeticTypingShiftCarrier.typed_context _ _ _ _ _ _ MF TU) as CD.
 pose proof (ArithmeticTypingShiftCarrier.typed_subject _ _ _ _ _ _ MF TU) as SU.
 pose proof (ArithmeticInsertionScopeSteps.successor_length _ _ _ _ _ CD) as BN.
 assert (BD:derives G (Le D (S.repl_bound F))) by (apply reflects;exact (field_bound _ _ _ _ _ 1 CD)).
 assert (BU:derives G (Le U (S.repl_bound F))) by (apply reflects;exact (field_bound _ _ _ _ _ 1 SU)).
 pose proof (ArithmeticContextInsertionBounds.base G (S.repl_bound F) D U BU) as BV.
 pose proof (ArithmeticContextInsertionCarrier.context_head G (S.repl_bound F) (Succ n) D (ext D U) BN BD BV) as HV.
 assert (BE:derives G (Le (ext D U) (S.context_bound F))).
 { eapply transitive;[exact (call_field G Context [Succ n;ext D U] 1)|].
   eapply transitive;[exact HV|exact (S.context_capacity _ _ MF)]. }
 assert (BS:derives G (Le W (S.shift_bound F))).
 { eapply transitive;[exact BW|exact (ArithmeticReadbackShiftCarrier.source_shift_bound _ _ (ArithmeticTypingShiftModels.readback_conditions _ _ MF))]. }
 eapply ArithmeticTypedSourcePrefixExtension.extend;[exact MR|exact MF|exact PF|exact N|exact B|exact BS| | |].
 - eapply transitive;[apply ArithmeticSerializationBounds.limit_monotone;exact (ArithmeticTypingShiftCarrier.replacement_shift_bound _ _ MF)|].
   eapply ArithmeticSubstitutionTransportCarrier.serialization_capacity;exact (ArithmeticTypingShiftModels.substitution_capacity _ _ MF).
 - eapply transitive;[|exact (ArithmeticTypingShiftModels.wf_capacity _ _ MF)].
   assert (BSN:derives G (Le (Succ n) (S.context_bound F))) by (eapply transitive;[exact BN|exact (ArithmeticTypingShiftCarrier.replacement_context_bound _ _ MF)]).
   repeat first [apply reflexive|exact BE|exact BSN|apply pair_monotone].
 - eapply transitive;[eapply ArithmeticLookupShiftCarrier.triple_bound;[exact BE|eapply transitive;[exact BS|exact (S.shift_context_capacity _ _ MF)]|exact (S.shift_context_capacity _ _ MF)]|].
   eapply transitive;[|exact (ArithmeticTypingShiftModels.lookup_target_capacity _ _ MF)].
   eapply transitive;[apply extend_right|apply extend_left].
Qed.
End ArithmeticTypedSourcePrefixStage.
Print Assumptions ArithmeticTypedSourcePrefixStage.extend.
