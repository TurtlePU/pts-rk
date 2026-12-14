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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBinderPackets ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticReadbackNodeCases ArithmeticReadbackLambdaCases ArithmeticNormalizedInversion ArithmeticRelativeHornActions ArithmeticNormalizedFacts.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceProductRead ArithmeticTypingInversion ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticNaturalFunctionality ArithmeticMaximumFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceProductTyping.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceImages.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackExport ArithmeticJointReadbackOutputPackage
 ArithmeticJointReadbackInitialSetup ArithmeticJointReadbackInitialApplication ArithmeticJointReadbackResources
 ArithmeticJointReadbackSetup ArithmeticJointReadbackData ArithmeticJointReadbackUniformApplication ArithmeticReadbackWitness
 ArithmeticRelativeModelCarrier ArithmeticTypedSourceTransfer ArithmeticHereditaryFacts ArithmeticHereditaryProgram.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTypedSourceApplicationReadback ArithmeticRawReadbackPackage
 ArithmeticRawSingleModelSyntax ArithmeticRawSingleModels ArithmeticHereditaryCarrier ArithmeticJointReadbackReplacementInput
 ArithmeticJointReadbackUniformReplacement ArithmeticElementaryReadbackNaturality ArithmeticFiniteSetActions.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceClassifierReadback ArithmeticEnvironmentQuotationModels
 ArithmeticConstructedSingleReadback ArithmeticSingleReadbackOutput ArithmeticSingleReadbackInput ArithmeticNormalEnvironmentBounds
 ArithmeticHereditaryConstructors ArithmeticEnvironmentReadbackProgram.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceSingletonReadback ArithmeticTypedSourceSubstitutionExposure
 ArithmeticVariableListBounds ArithmeticElementaryIdentityModels ArithmeticIdentityModelSyntax ArithmeticIdentityEnvironmentSyntax
 ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds ArithmeticHereditaryCarrier
 ArithmeticTypedSourceLambda ArithmeticTypedSourceLeafPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceSubstituteReadback ArithmeticTypedSourceNormalizationClosure
 ArithmeticTypedSourceSortedWorker ArithmeticTypedSourceImageApplication ArithmeticTypedSourceProductTyping
 ArithmeticTypedSourceImageBinders ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation.
From PTSrk.SelfConsistency Require Import ArithmeticSourceEqualityPackets ArithmeticTypedSourceApplicationClosure.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceEqualityReadback ArithmeticTypedSourceSubstituteReadback ArithmeticHereditaryConstructors ArithmeticTypedSourceLeafPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationEquality ArithmeticTypedSourceSortedWorker
 ArithmeticTypedSourceNormalizationClosure ArithmeticSourceEqualityPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceCompletedApplication ArithmeticTypedSourcePairedWorker ArithmeticFusedWorkerStep.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceGradeCertificate ArithmeticTypedSourceBetaRule ArithmeticTypedSourceApplicationClosure ArithmeticTypedSourceSuppliedBeta.
Module ArithmeticTypedSourceBetaGrade.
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
Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.







Module A:=ArithmeticTypedSourceApplicationReadback.ArithmeticTypedSourceApplicationReadback.
Module C:=ArithmeticTypedSourceApplicationClosure.ArithmeticTypedSourceApplicationClosure.
Module I:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Module E:=ArithmeticSourceEqualityPackets.ArithmeticSourceEqualityPackets.
Module B:=ArithmeticTypedSourceSubstituteReadback.ArithmeticTypedSourceSubstituteReadback.
Module S:=ArithmeticTypedSourceSingletonReadback.ArithmeticTypedSourceSingletonReadback.
Module J:=ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Module L:=ArithmeticTypedSourceLeafPackets.ArithmeticTypedSourceLeafPackets.
Module R:=ArithmeticTypedSourceEqualityReadback.ArithmeticTypedSourceEqualityReadback.

Module N:=ArithmeticTypedSourceNormalizationClosure.ArithmeticTypedSourceNormalizationClosure.
Module K:=ArithmeticTypedSourceSortedWorker.ArithmeticTypedSourceSortedWorker.
Module F:=ArithmeticTypedSourceTransfer.ArithmeticTypedSourceTransfer.

Module P0:=ArithmeticTypedSourcePairedWorker.ArithmeticTypedSourcePairedWorker.
Definition from_values G P Q W O n D A0 U0 t T u arg d c a rawC C0 cc res s g z M r v T0 (H:derives G (ArithmeticTypedSourceBetaRule.input P Q W O n D A0 U0 t T u arg d c a rawC C0 cc res s g z M))
 (BT:derives G (Le T0 M))
 (WORK:derives G (P0.value P r n D U0 T C0 arg g v T0)):
 derives G (ArithmeticTypedSourceGradeCertificate.grade Q n D s z).
Proof.
 pose proof (and_left _ _ _ H) as MP;pose proof (and_right _ _ _ H) as H1.
 pose proof (and_left _ _ _ H1) as MQ;pose proof (and_right _ _ _ H1) as H2.
 pose proof (and_left _ _ _ H2) as MO;pose proof (and_right _ _ _ H2) as H3.
 pose proof (and_left _ _ _ H3) as BW;pose proof (and_right _ _ _ H3) as H4.
 pose proof (and_left _ _ _ H4) as OS;pose proof (and_right _ _ _ H4) as H5.
 pose proof (and_left _ _ _ H5) as OB;pose proof (and_right _ _ _ H5) as H6.
 pose proof (and_left _ _ _ H6) as NG;pose proof (and_right _ _ _ H6) as H7.
 pose proof (and_left _ _ _ H7) as RA;pose proof (and_right _ _ _ H7) as H8.
 pose proof (and_left _ _ _ H8) as RT;pose proof (and_right _ _ _ H8) as H9.
 pose proof (and_left _ _ _ H9) as RU;pose proof (and_right _ _ _ H9) as H10.
 pose proof (and_left _ _ _ H10) as RC;pose proof (and_right _ _ _ H10) as H11.
 pose proof (and_left _ _ _ H11) as CA;pose proof (and_right _ _ _ H11) as H12.
 pose proof (and_left _ _ _ H12) as CS;pose proof (and_right _ _ _ H12) as H13.
 pose proof (and_left _ _ _ H13) as HS;pose proof (and_right _ _ _ H13) as H14.
 pose proof (and_left _ _ _ H14) as HB;pose proof (and_right _ _ _ H14) as H15.
 pose proof (and_left _ _ _ H15) as HH;pose proof (and_right _ _ _ H15) as H16.
 pose proof (and_left _ _ _ H16) as IO;pose proof (and_right _ _ _ H16) as H17.
 pose proof (and_left _ _ _ H17) as IW;pose proof (and_right _ _ _ H17) as H18.
 pose proof (and_left _ _ _ H18) as RH;pose proof (and_right _ _ _ H18) as H19.
 pose proof (and_left _ _ _ H19) as CS0;pose proof (and_right _ _ _ H19) as H20.
 pose proof (and_left _ _ _ H20) as CQ;pose proof (and_right _ _ _ H20) as BN.
 pose proof (and_left _ _ _ WORK) as H0;pose proof (and_right _ _ _ WORK) as ST.
 pose proof (and_left _ _ _ H0) as SB;pose proof (and_right _ _ _ H0) as V1.
 pose proof (and_left _ _ _ V1) as SF;pose proof (and_right _ _ _ V1) as V2.

 pose proof (C.inclusion _ _ _ _ _ MP CA) as INC.
 eapply (ArithmeticTypedSourceGradeCertificate.quoted G Q M n D s T0 g z z);[exact MQ|exact (F.numeric _ _ _ Natural _ INC NG)|apply reflexive| |exact (F.auxiliary _ _ _ Typing _ INC (and_left _ _ _ ST))|exact (F.auxiliary _ _ _ Normal _ INC (and_right _ _ _ ST))|exact CS0|exact CQ|exact BN|exact BT].
 eapply (B.classifier G P Q W O r n u rawC s arg d cc C0 T0);[|exact IO|exact IW].
 do 9 (apply and_intro;[assumption|]);exact SF.
Defined.
Theorem beta G P Q W O n D A0 U0 t T u arg d c a rawC C0 cc res s g z M r (H:derives G (ArithmeticTypedSourceBetaRule.input P Q W O n D A0 U0 t T u arg d c a rawC C0 cc res s g z M))
 (WORK:derives G (P0.result P M r n D U0 T C0 arg g)):derives G (ArithmeticTypedSourceGradeCertificate.grade Q n D s z).
Proof.
 pose proof (push 2 M G _ H) as PH;unfold raise in PH;rewrite ArithmeticTypedSourceBetaRule.input_rename in PH.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact WORK];unfold raise;rewrite ArithmeticTypedSourceGradeCertificate.grade_rename.
 eapply (from_values _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Var 1) (Var 0));[apply under;exact PH|apply under;exact (ArithmeticClauseAssignments.variable_bound 2 M G 0 ltac:(lia))|apply here].
Qed.
End ArithmeticTypedSourceBetaGrade.
Print Assumptions ArithmeticTypedSourceBetaGrade.beta.
