(** Application replacement: two smaller replacements followed by the
    smaller actual Apply callback, retaining the constructed masses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackNodeCases.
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
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBinderResources ArithmeticJointReadbackBinderSupport ArithmeticJointReadbackBinderAssembly ArithmeticWorkerWorkSource ArithmeticWorkerWorkBounds ArithmeticHereditaryCarrier ArithmeticSharedEnvironmentAgreement.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBinderInputs.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackCallback ArithmeticJointReadbackApplicationInputs.
Module ArithmeticJointReadbackReplacementApplication.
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
Import ArithmeticJointReadbackBinderAssembly.ArithmeticJointReadbackBinderAssembly.
Import ArithmeticJointReadbackBinderInputs.ArithmeticJointReadbackBinderInputs.
Definition from_components G P h r n k E F t u c d N U x y outv w l s a e mu p q wi wj wk vx vy
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (replacement P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e))
 (HW:derives G (Le (Succ (Add (Add wi wj) wk)) w))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass mu p q) s))
 (RT:derives G (read P ArithmeticNormalizedProgram.ReadA k t c N p))
 (RU:derives G (read P ArithmeticNormalizedProgram.ReadN k u d U q))
 (WT:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r;n;F;N;vx] wi))
 (WU:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r;n;F;U;vy] wj))
 (WK:derives G (worked P ArithmeticWorkerWorkProgram.Apply [r;n;vx;vy;outv] wk))
 (DT:derives G (raw P n E t x)) (DU:derives G (raw P n E u y)) :
 derives G (result P n (binary TApp x y) outv (bound l w s)).
Proof.
 pose proof (replacement_resources G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI) as HC.
 assert (WW:derives G (Le (Add wi wj) w)) by
 (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply forget_successor;exact HW]).
 assert (WI:derives G (Le wi w)) by
 (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact WW]).
 assert (WJ:derives G (Le wj w)) by
 (eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact WW]).
 assert (PS:derives G (Le (Succ p) s)).
 { eapply transitive;[|exact HS].
   eapply transitive;[apply successor_monotone,ArithmeticAdditionCancellation.extend_right|apply ArithmeticReadbackMassConstructors.join_right]. }
 pose proof (ArithmeticJointReadbackReplacementExpansion.mass_tail G mu p q s HS) as QS.
 assert (EI:derives G (Le (Succ (bound l wi p)) (bound l w s))) by
 (apply forget_successor,two_edges,ArithmeticReadbackRecursionFuel.mass_child;
 [exact (common_log_floor G P l w s a e n k HC)|exact WI|exact PS]).
 assert (EJ:derives G (Le (Succ (bound l wj q)) (bound l w s))) by
 (apply forget_successor,two_edges,ArithmeticReadbackRecursionFuel.mass_child;
 [exact (common_log_floor G P l w s a e n k HC)|exact WJ|exact QS]).
 pose proof (ArithmeticJointReadbackApplicationInputs.component G P false r n k E F t u c d N U x y outv w l s a e p wi vx
 HM HI WI (forget_successor G p s PS) RT WT DT) as IT.
 pose proof (ArithmeticJointReadbackApplicationInputs.component G P true r n k E F t u c d N U x y outv w l s a e q wj vy
 HM HI WJ (forget_successor G q s QS) RU WU DU) as IU.
 assert (OT:derives G (result P n x vx (bound l wi p))) by
 (eapply prior_replacement;[exact IH|eapply transitive;[exact EI|exact HB]|exact IT]).
 assert (OU:derives G (result P n y vy (bound l wj q))) by
 (eapply prior_replacement;[exact IH|eapply transitive;[exact EJ|exact HB]|exact IU]).
 eapply ArithmeticJointReadbackCallback.callback_results;
 [exact HM|exact IH|exact HB|exact HI|exact HW| | |exact WK].
 - eapply result_enlarge;[exact HM| | |exact OT].
   + eapply transitive;[apply bound_monotone;[apply reflexive|exact WI|apply reflexive]|exact (output_mass G P l w s a e n k HC)].
   + apply bound_monotone;[apply reflexive|apply reflexive|apply forget_successor;exact PS].
 - eapply result_enlarge;[exact HM| | |exact OU].
   + eapply transitive;[apply bound_monotone;[apply reflexive|exact WJ|apply reflexive]|exact (output_mass G P l w s a e n k HC)].
   + apply bound_monotone;[apply reflexive|apply reflexive|apply forget_successor;exact QS].
Defined.
End ArithmeticJointReadbackReplacementApplication.
Print Assumptions ArithmeticJointReadbackReplacementApplication.from_components.
