(** Lift the pointwise supported environment in the fixed joint models.
    The old masses are retained and the fresh variable has mass 29. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSharedEnvironmentAgreement.
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticMultiplicationOrder.
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesProgram.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportSyntax
 ArithmeticReadbackSupportEntry ArithmeticHornProofs ArithmeticEnvironmentScopeCases ArithmeticEnvironmentLookupViews
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticEnvironmentReadbackProgram.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentLookupReconstruction
 ArithmeticHereditaryConstructors ArithmeticStructuralCallBounds ArithmeticCallSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportProjection
 ArithmeticReadbackSupportEnvironment ArithmeticReadbackRecoveryBounds ArithmeticInductionSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSetup ArithmeticReplacementCodeSetup ArithmeticSubstitutionCodeSetup ArithmeticReadbackRawReserve ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticRawReplacementProgram ArithmeticWeakTargetNodesSyntax ArithmeticTermNodesBounds ArithmeticUniformRawReplacement ArithmeticRecoveredRawWeak ArithmeticReadbackMassBudget ArithmeticReadbackMassDegree ArithmeticReadbackSupportAssembly ArithmeticReadbackMassResources ArithmeticNumericEnvelopes ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticBoundedTermNodes ArithmeticEnvironmentNodesProgram ArithmeticReadbackRecursionFuel.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackSetup ArithmeticNaturalTotality ArithmeticReadbackFunctionSyntax ArithmeticEnvironmentCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackData ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticCertificateMassPositive ArithmeticNumericSlack ArithmeticExponentLaws ArithmeticReadbackMassConstructors ArithmeticReadbackMassLinear.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackResources ArithmeticJointReadbackSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticPrefixRules.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackRanges ArithmeticNormalizedInversion ArithmeticCertificateMassViews ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticFactTransport ArithmeticTreeDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackCountReserve ArithmeticReadbackStepReserve
 ArithmeticWeakTargetCodeSetup ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticPairEnvelope
 ArithmeticCallEnvelope ArithmeticWeakTargetCodeEnvelope ArithmeticJointReadbackAtomic ArithmeticReplacementCodeBudget.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackUpdates ArithmeticEnvironmentNodesMonotone
 ArithmeticUniformRawTransfer ArithmeticReplacementCodeEnvelope ArithmeticReplacementCodeSyntax
 ArithmeticReplacementCodeReserves ArithmeticShiftNodesSyntax ArithmeticReplacementNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackRaw ArithmeticUniformRawWeak
 ArithmeticUniformRawWeakSyntax ArithmeticCountedModelSyntax ArithmeticNumeralDeductions ArithmeticCertificateMassBinaryView.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackExpansion ArithmeticTermNodesViews
 ArithmeticScopeViews ArithmeticScopeConstructors ArithmeticRawExponentBudget ArithmeticReadbackMassLinear.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackStructural ArithmeticJointReadbackReplacementExpansion.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesPreservation.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBinderResources ArithmeticReadbackSupportShiftSetup ArithmeticReadbackSupportShift ArithmeticReadbackSupportLift ArithmeticEnvironmentMapScope ArithmeticReadbackConstructors.
Module ArithmeticJointReadbackBinderSupport.
Import ArithmeticPrefixRules.ArithmeticPrefixRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.
Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticReadbackSupportSyntax.ArithmeticReadbackSupportSyntax.
Import ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Import ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup.
Import ArithmeticReadbackMassBudget.ArithmeticReadbackMassBudget ArithmeticReadbackMassDegree.ArithmeticReadbackMassDegree.
Import ArithmeticJointReadbackData.ArithmeticJointReadbackData.

Import ArithmeticJointReadbackResources.ArithmeticJointReadbackResources ArithmeticJointReadbackSyntax.ArithmeticJointReadbackSyntax.
Import ArithmeticJointReadbackRanges.ArithmeticJointReadbackRanges.

Import ArithmeticJointReadbackUpdates.ArithmeticJointReadbackUpdates.

Import ArithmeticJointReadbackRaw.ArithmeticJointReadbackRaw.

Import ArithmeticJointReadbackExpansion.ArithmeticJointReadbackExpansion.

Import ArithmeticJointReadbackStructural.ArithmeticJointReadbackStructural.

Import ArithmeticJointReadbackBinderResources.ArithmeticJointReadbackBinderResources.
Definition shift_frame P:=ArithmeticReadbackSupportShiftSetup.SupportShiftParameters
 (mass_resource P) (mass_table P) (syntax_bound P) (syntax_table P)
 (normal_bound P) (normal_table P) (map_bound P) (map_table P)
 (syntax_bound P) (syntax_table P) (normal_bound P) (normal_table P) (endpoint P).
Definition shift_conditions G P (HM:derives G (conditions P)) :
 derives G (ArithmeticReadbackSupportShiftSetup.conditions (shift_frame P)).
Proof.
 apply and_intro;[exact (mass_model G P HM)|].
 apply and_intro;[exact (original_model G P HM)|].
 apply and_intro;[exact (normal_model G P HM)|].
 apply and_intro;[exact (environment_model G P HM)|].
 apply and_intro;[exact (original_model G P HM)|].
 apply and_intro;[exact (normal_model G P HM)|].
 apply and_intro;[exact (lookup_capacity G P HM)|].
 apply and_intro;[exact (shift_original_capacity G P HM)|].
 apply and_intro;[exact (shift_normal_capacity G P HM)|apply eq_reflexivity].
Defined.
Definition fresh_read G P l w s a e n k D
 (HM:derives G (conditions P)) (HC:derives G (common P l w s a e n k))
 (BN:derives G (Le (Succ n) (context_limit P)))
 (BD:derives G (Le (lifted D) (Exp (code_log P)))) :
 derives G (result P (Succ n) (unary TVar Zero) (unary TVar Zero) (Exp l)).
Proof.
 assert (BF:derives G (Le (unary TVar Zero) (Exp (code_log P)))) by
 (eapply transitive;[apply forget_successor,second_bound|exact BD]).
 assert (FN:derives G (Le (Succ n) (endpoint P))) by
 (eapply transitive;[exact BN|apply ArithmeticAdditionCancellation.extend_right]).
 assert (FF:derives G (Le (unary TVar Zero) (endpoint P))) by
 (eapply transitive;[exact BF|apply ArithmeticDigitBounds.extend_left]).
 assert (SF:derives G (scope P (Succ n) (unary TVar Zero))).
 { eapply (ArithmeticScopeConstructors.leaf G true);[exact (original_model G P HM)| |apply successor_monotone,zero|].
   - exact (ArithmeticEnvironmentMapScope.natural_zero G (environment_frame P (nodes P))
     (ArithmeticReplacementCodeSetup.scope_models G _ _ _ _ _ (raw_models G P HM))).
   - exact (scope_head G P (Succ n) (unary TVar Zero) HM BN BF). }
 pose proof (ArithmeticReadbackSupportLift.fresh_budget G l (common_log_floor G P l w s a e n k HC)) as FB.
 pose proof (input_mass G P l w s a e n k HC) as BM.
 assert (FM:derives G (Le ArithmeticReadbackSupportLift.fresh_mass (mass_limit (mass_resource P)))) by
 (eapply transitive;[exact FB|exact BM]).
 pose proof (ArithmeticReadbackSupportAssembly.leaf G true (mass_resource P) (endpoint P)
 (mass_table P) (syntax_table P) (Succ (syntax_bound P)) (normal_bound P) (normal_table P) (Succ n) Zero
 (mass_model G P HM) (normal_model G P HM) (assembly_capacity G P HM) SF FN FF
 (transitive G _ _ _ (ArithmeticReadbackMassConstructors.join_right G _ _) FM)) as HA.
 eapply ArithmeticReadbackSupportSyntax.from_supported;[exact (mass_model G P HM)|exact BM|exact FB|].
 eapply ArithmeticReadbackSupportAssembly.atomic;
 [exact (mass_model G P HM)|exact (normal_model G P HM)|exact (assembly_capacity G P HM)| |exact HA|exact FM|exact FN|exact FF|exact FF].
 apply ArithmeticReadbackMassConstructors.tag_fact;[exact (mass_model G P HM)|].
 eapply transitive;[apply ArithmeticReadbackMassConstructors.join_left|exact FM].
Defined.
Definition supported_lift G P l w s a e n k E F D Q
 (HM:derives G (conditions P)) (HC:derives G (common P l w s a e n k))
 (HE:derives G (environment P n k E F l))
 (HD:derives G (ArithmeticRawReplacementProgram.fact (raw_table P) (Succ (map_bound P)) ArithmeticRawReplacementProgram.Map [E;D]))
 (HQ:derives G (ArithmeticHereditaryFacts.fact (map_table P) (Succ (map_bound P)) ArithmeticHereditaryProgram.EnvShift [F;Q]))
 (BN:derives G (Le (Succ n) (context_limit P)))
 (BE:derives G (Le E (endpoint P))) (BF:derives G (Le F (endpoint P)))
 (BD:derives G (Le (lifted D) (Exp (code_log P)))) (BQ:derives G (Le Q (endpoint P))) :
 derives G (environment P (Succ n) (Succ k) (lifted D) (lifted Q) l).
Proof.
 pose proof (ArithmeticSharedEnvironmentAgreement.map_preserved G false true (map_bound P)
 (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (map_table P) E D
 (raw_model G P HM) (environment_model G P HM) HD) as MD.
 eapply ArithmeticReadbackSupportEnvironment.extension;[exact (environment_model G P HM)| |].
 - eapply (ArithmeticReadbackSupportShift.shift G (shift_frame P));
   [exact (shift_conditions G P HM)|exact HE|exact MD|exact HQ|].
   apply and_intro;[eapply transitive;[exact BN|apply ArithmeticAdditionCancellation.extend_right]|].
   apply and_intro;[eapply transitive;[exact (input_context_bound G P l w s a e n k HC)|apply ArithmeticAdditionCancellation.extend_right]|].
   apply and_intro;[exact BE|apply and_intro;[exact BF|]].
   apply and_intro.
   + eapply transitive;[apply forget_successor,first_bound|].
     eapply transitive;[exact BD|apply ArithmeticDigitBounds.extend_left].
   + apply and_intro;[exact BQ|apply and_intro;[exact (input_mass G P l w s a e n k HC)|apply eq_reflexivity]].
 - exact (fresh_read G P l w s a e n k D HM HC BN BD).
Defined.
End ArithmeticJointReadbackBinderSupport.
Print Assumptions ArithmeticJointReadbackBinderSupport.fresh_read.
Print Assumptions ArithmeticJointReadbackBinderSupport.supported_lift.
