(** Both replacement children of an application retain the parent raw
    bounds and environments. Actual worker facts supply the source facts. *)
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
Module ArithmeticJointReadbackApplicationInputs.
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
Definition choose (side:bool) (x y:term):=if side then y else x.
Lemma choose_rename side x y rho : rename_term rho (choose side x y)=choose side (rename_term rho x) (rename_term rho y).
Proof. destruct side;reflexivity. Qed.
Definition component G P side r n k E F t u c d N U x y outv w l s a e m wc vc
 (HM:derives G (conditions P)) (HI:derives G (replacement P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e))
 (HW:derives G (Le wc w)) (HP:derives G (Le m s))
 (HR:derives G (read P (ArithmeticReadbackFunctionSyntax.op side) k (choose side t u) (choose side c d) (choose side N U) m))
 (HF:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r;n;F;choose side N U;vc] wc))
 (HD:derives G (raw P n E (choose side t u) (choose side x y))) :
 derives G (replacement P side r n k E F (choose side t u) (choose side c d) (choose side N U) (choose side x y) vc wc l m a e).
Proof.
 pose proof (replacement_resources G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI) as HC.
 pose proof (ArithmeticScopeViews.node_children G AppNode (syntax_bound P) (syntax_table P) k t u (original_model G P HM) (replacement_input_scope G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI)) as ST.
 pose proof (ArithmeticScopeViews.node_children G AppNode (syntax_bound P) (syntax_table P) n x y (original_model G P HM) (replacement_output_scope G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI)) as SX.
 pose proof (count_children G P AppNode a t u HM (replacement_input_count G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI)) as CT.
 pose proof (count_children G P AppNode a x y HM (replacement_output_count G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI)) as CX.
 unfold replacement;apply and_intro.
 - exact (ArithmeticJointReadbackAtomic.common_smaller G P l w s a e n k wc m HC HW HP).
 - apply and_intro;[exact HR|].
   apply and_intro;[exact (worker_source G P ArithmeticWorkerWorkProgram.Replace [r;n;F;choose side N U;vc] wc eq_refl HM HF)|].
   apply and_intro;[exact HF|].
   apply and_intro;[exact (replacement_environment G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI)|].
   apply and_intro;[exact (replacement_raw_scope G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI)|].
   apply and_intro;[exact (replacement_normal_scope G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI)|].
   apply and_intro;[exact HD|].
   apply and_intro;[destruct side;[exact (and_right _ _ _ ST)|exact (and_left _ _ _ ST)]|].
   apply and_intro;[destruct side;[exact (and_right _ _ _ SX)|exact (and_left _ _ _ SX)]|].
   apply and_intro;[destruct side;[exact (and_right _ _ _ CT)|exact (and_left _ _ _ CT)]|].
   apply and_intro;[destruct side;[exact (and_right _ _ _ CX)|exact (and_left _ _ _ CX)]|].
   apply and_intro;[exact (replacement_raw_list G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI)|].
   apply and_intro;[exact (replacement_normal_list G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI)|].
   apply and_intro;[exact (replacement_environment_code G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI)|].
   apply and_intro.
   + destruct side;eapply ArithmeticRawExponentBudget.code_smaller;
     [apply forget_successor,second_bound|exact (replacement_input_code G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI)|apply forget_successor,first_bound|exact (replacement_input_code G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI)].
   + apply and_intro.
     * destruct side;eapply ArithmeticRawExponentBudget.code_smaller;
     [apply forget_successor,second_bound|exact (replacement_output_code G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI)|apply forget_successor,first_bound|exact (replacement_output_code G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI)].
     * apply eq_reflexivity.
Defined.
End ArithmeticJointReadbackApplicationInputs.
Print Assumptions ArithmeticJointReadbackApplicationInputs.component.
