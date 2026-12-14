(** Identity environments retain scope, exact entry counts and small-mass readbacks. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackIdentitySyntax ArithmeticJointReadbackBinderSupport ArithmeticJointReadbackBinderInputs ArithmeticEnvironmentNodes.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackIdentityValues ArithmeticJointReadbackIdentity ArithmeticScopedNodeWitness.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBetaEnvironment ArithmeticQuoteSlack ArithmeticRawSingleSubstitution ArithmeticHereditaryCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBetaPreparation.
Module ArithmeticJointReadbackBetaInputs.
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
Import ArithmeticJointReadbackIdentitySyntax.ArithmeticJointReadbackIdentitySyntax.
Import ArithmeticJointReadbackBetaEnvironment.ArithmeticJointReadbackBetaEnvironment.
Import ArithmeticJointReadbackBetaPreparation.ArithmeticJointReadbackBetaPreparation.
Definition code_increase G P a e : derives G (Le e (beta_exponent P a e)).
Proof. eapply transitive;apply ArithmeticReplacementCodeBudget.input_lower. Defined.
Definition common_child G P l w s a e n wr sb E b x
 (HC:derives G (common P l w s a e n n))
 (HW:derives G (Le (Succ wr) w)) (HB:derives G (Le sb s)) (HP:derives G (Le (Succ Zero) sb))
 (HD:derives G (raw_data P a (pushed_exponent P a e) (bound l wr sb) n E b x)) :
 derives G (common P l wr sb (Add a a) (beta_exponent P a e) n (Succ n)).
Proof.
 pose proof (ArithmeticJointReadbackAtomic.common_smaller G P l w s a e n n wr sb HC (forget_successor _ _ _ HW) HB) as CH.
 unfold common;apply and_intro;[exact (common_log_floor G P l wr sb a e n n CH)|].
 apply and_intro;[exact (common_mass_ceiling G P l wr sb a e n n CH)|].
 apply and_intro;[exact (common_mass_resource_bound G P l wr sb a e n n CH)|].
 apply and_intro;[eapply transitive;[exact (common_count_floor G P l wr sb a e n n CH)|apply ArithmeticAdditionCancellation.extend_right]|].
 apply and_intro;[eapply transitive;[exact (common_source_count G P l wr sb a e n n CH)|apply ArithmeticExponentLaws.monotone,ArithmeticAdditionCancellation.extend_right]|].
 apply and_intro;[eapply transitive;[exact (common_source_envelope G P l wr sb a e n n CH)|apply code_increase]|].
 apply and_intro;[exact (and_left _ _ _ HD)|].
 apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ HD))|].
 apply and_intro;[exact (common_target_context G P l wr sb a e n n CH)|].
 apply and_intro;[|apply eq_reflexivity].
 eapply context_step;[exact (common_target_context G P l w s a e n n HC)|].
 apply ArithmeticReadbackRawReserve.edge.
 exact (ArithmeticReadbackRecursionFuel.work_child G l w wr s sb (common_log_floor G P l w s a e n n HC) HW HB HP).
Defined.
Definition recursive_inputs G P l w s a e n I u U r b db B x v wr sb
 (HM:derives G (conditions P)) (HC:derives G (common P l w s a e n n))
 (HW:derives G (Le (Succ wr) w)) (HB:derives G (Le sb s))
 (RD:derives G (read P ArithmeticNormalizedProgram.ReadN (Succ n) b db B sb))
 (WF:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r;n;binary GExtend I U;B;v] wr))
 (PD:derives G (push_data P l a n I u U))
 (ST:derives G (scope P (Succ n) b)) (CT:derives G (counted P a b))
 (EE:derives G (ArithmeticPairEnvelope.envelope (pushed_exponent P a e) (binary GExtend I u)))
 (ET:derives G (ArithmeticPairEnvelope.envelope e b))
 (HD:derives G (raw_data P a (pushed_exponent P a e) (bound l wr sb) n (binary GExtend I u) b x)) :
 derives G (replacement P true r n (Succ n) (binary GExtend I u) (binary GExtend I U) b db B x v wr l sb (Add a a) (beta_exponent P a e)).
Proof.
 pose proof (common_child G P l w s a e n wr sb (binary GExtend I u) b x HC HW HB (read_positive G P _ _ _ _ _ _ HM RD) HD) as CH.
 pose proof (and_left _ _ _ PD) as SE.
 pose proof (and_left _ _ _ (and_right _ _ _ PD)) as SF.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ PD))) as PE.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ PD)))) as LE.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ PD)))) as LF.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HD))) as RX.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HD)))) as SX.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HD))))) as CX.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HD))))) as EX.
 assert (AB:derives G (Le (Exp a) (Exp (Add a a)))) by (apply ArithmeticExponentLaws.monotone,ArithmeticAdditionCancellation.extend_right).
 assert (BS:derives G (Le (Exp (Add a a)) (nodes P))) by (apply ArithmeticExponentLaws.monotone;exact (current_count G P l wr sb (Add a a) (beta_exponent P a e) n (Succ n) CH)).
 unfold replacement;apply and_intro;[exact CH|].
 apply and_intro;[exact RD|].
 apply and_intro;[eapply ArithmeticJointReadbackBinderInputs.worker_source;[reflexivity|exact HM|exact WF]|].
 apply and_intro;[exact WF|].
 apply and_intro;[exact PE|].
 apply and_intro;[exact SE|].
 apply and_intro;[exact SF|].
 apply and_intro;[exact RX|].
 apply and_intro;[exact ST|].
 apply and_intro;[exact SX|].
 apply and_intro;[exact (ArithmeticBoundedTermNodes.enlarge G _ _ _ _ _ AB CT)|].
 apply and_intro;[exact CX|].
 apply and_intro.
 - eapply list_enlarge;[exact HM|exact AB|exact BS| |exact LE].
   apply reflects;exact (field_bound G (map_table P) (Succ (map_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;Succ n;binary GExtend I u] 2 SE).
 - apply and_intro.
   + eapply list_enlarge;[exact HM|exact AB|exact BS| |exact LF].
     apply reflects;exact (field_bound G (map_table P) (Succ (map_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;Succ n;binary GExtend I U] 2 SF).
   + apply and_intro;[eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticReplacementCodeBudget.input_lower|exact EE]|].
     apply and_intro;[eapply ArithmeticCallEnvelope.enlarge;[apply code_increase|exact ET]|].
     apply and_intro;[exact EX|apply eq_reflexivity].
Defined.
End ArithmeticJointReadbackBetaInputs.
Print Assumptions ArithmeticJointReadbackBetaInputs.recursive_inputs.
