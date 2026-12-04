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
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBetaInputs ArithmeticJointReadbackBetaResult.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBetaCore ArithmeticJointReadbackBetaView ArithmeticPushEnvironmentViews ArithmeticJointReadbackBinderRead.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackFields ArithmeticJointReadbackLeaves ArithmeticJointReadbackVariables ArithmeticJointReadbackAtomic ArithmeticJointReadbackNeutral ArithmeticJointReadbackBinderCase ArithmeticJointReadbackApplicationCase ArithmeticJointReadbackApplicationExpansion ArithmeticJointReadbackBetaCase.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackReplacementBranches ArithmeticJointReadbackApplicationBranches.
Module ArithmeticJointReadback.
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
Import ArithmeticJointReadbackBetaInputs.ArithmeticJointReadbackBetaInputs.
Import ArithmeticJointReadbackFields.ArithmeticJointReadbackFields ArithmeticJointReadbackSyntax.ArithmeticJointReadbackSyntax.
Definition replacement_step G P normal h r n k E F t c N x v w l s a e
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) :
 derives G (result P n x v (bound l w s)).
Proof.
 pose proof (and_right _ _ _ (replacement_read G P normal r n k E F t c N x v w l s a e HI)) as RF.
 eapply ArithmeticNormalizedFacts.cases;[|exact (normal_model G P HM)|exact RF].
 destruct normal.
 - split;[exact (ArithmeticJointReadbackReplacementBranches.atomic_branch G P h r n k E F t c N x v w l s a e HM IH HB HI)|].
   split;[exact (ArithmeticJointReadbackReplacementBranches.lambda_branch G P h r n k E F t c N x v w l s a e HM IH HB HI)|].
   split;[exact (ArithmeticJointReadbackReplacementBranches.expand_branch G P h r n k E F t c N x v w l s a e HM IH HB HI)|exact tt].
 - split;[exact (ArithmeticJointReadbackReplacementBranches.sort_branch G P h r n k E F t c N x v w l s a e HM IH HB HI)|].
   split;[exact (ArithmeticJointReadbackReplacementBranches.variable_branch G P h r n k E F t c N x v w l s a e HM IH HB HI)|].
   split;[exact (ArithmeticJointReadbackReplacementBranches.product_branch G P h r n k E F t c N x v w l s a e HM IH HB HI)|].
   split;[exact (ArithmeticJointReadbackReplacementBranches.application_branch G P h r n k E F t c N x v w l s a e HM IH HB HI)|exact tt].
Defined.
Definition application_step G P h r n f c F u d U v w l s q a e
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (application P r n f c F u d U v w l s q a e)) :
 derives G (result P n (binary TApp f u) v (bound l w s)).
Proof.
 pose proof (and_right _ _ _ (application_function G P r n f c F u d U v w l s q a e HI)) as RF.
 eapply ArithmeticNormalizedFacts.cases;[|exact (normal_model G P HM)|exact RF].
 split;[exact (ArithmeticJointReadbackApplicationBranches.atomic_branch G P h r n f c F u d U v w l s q a e HM IH HB HI)|].
 split;[exact (ArithmeticJointReadbackApplicationBranches.lambda_branch G P h r n f c F u d U v w l s q a e HM IH HB HI)|].
 split;[exact (ArithmeticJointReadbackApplicationBranches.expand_branch G P h r n f c F u d U v w l s q a e HM IH HB HI)|exact tt].
Defined.
Definition replace_at_step G P normal h (HM:derives G (conditions P)) (IH:derives G (before (property P) h)) :
 derives G (replace_at P normal h).
Proof.
 pose proof (push 15 (range P) G _ HM) as PM;unfold ArithmeticQuantifierBlocks.raise in PM;rewrite conditions_rename in PM.
 pose proof (push 15 (range P) G _ IH) as PI;unfold ArithmeticQuantifierBlocks.raise in PI;rewrite before_rename,property_rename in PI.
 unfold replace_at;apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
 eapply replacement_step;[relax PM|relax PI|apply under,here|apply here].
Defined.
Definition apply_at_step G P h (HM:derives G (conditions P)) (IH:derives G (before (property P) h)) :
 derives G (apply_at P h).
Proof.
 pose proof (push 15 (range P) G _ HM) as PM;unfold ArithmeticQuantifierBlocks.raise in PM;rewrite conditions_rename in PM.
 pose proof (push 15 (range P) G _ IH) as PI;unfold ArithmeticQuantifierBlocks.raise in PI;rewrite before_rename,property_rename in PI.
 unfold apply_at;apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
 eapply application_step;[relax PM|relax PI|apply under,here|apply here].
Defined.
Definition joint_step G P h (HM:derives G (conditions P)) (IH:derives G (before (property P) h)) :
 derives G (joint P h).
Proof.
 apply and_intro;[exact (replace_at_step G P true h HM IH)|].
 apply and_intro;[exact (replace_at_step G P false h HM IH)|exact (apply_at_step G P h HM IH)].
Defined.
Definition all_joint G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply joint_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;eapply joint_step;[relax PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end;apply here.
Defined.
Definition replace G P normal r n k E F t c N x v w l s a e
 (HM:derives G (conditions P)) (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) :
 derives G (result P n x v (bound l w s)).
Proof.
 pose proof (all_elim G _ (bound l w s) (all_joint G P HM)) as H;rewrite property_inst in H.
 eapply use_replace;[exact (replacement_range G P normal r n k E F t c N x v w l s a e HI)| |apply reflexive|exact HI].
 destruct normal;[eapply and_left|eapply and_left;eapply and_right];exact H.
Defined.
Definition apply G P r n f c F u d U v w l s q a e
 (HM:derives G (conditions P)) (HI:derives G (application P r n f c F u d U v w l s q a e)) :
 derives G (result P n (binary TApp f u) v (bound l w s)).
Proof.
 pose proof (all_elim G _ (bound l w s) (all_joint G P HM)) as H;rewrite property_inst in H.
 eapply use_apply;[exact (application_range G P r n f c F u d U v w l s q a e HI)| |apply reflexive|exact HI].
 eapply and_right;eapply and_right;exact H.
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 21 (let P:=JointReadbackParameters
 (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11)
 (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)
 in Imp (conditions P) (All (property P))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 21 apply all_intro;apply imp_intro;apply all_joint;apply here. Defined.
End ArithmeticJointReadback.
Print Assumptions ArithmeticJointReadback.all_joint.
Print Assumptions ArithmeticJointReadback.replace.
Print Assumptions ArithmeticJointReadback.apply.
Print Assumptions ArithmeticJointReadback.universal.
