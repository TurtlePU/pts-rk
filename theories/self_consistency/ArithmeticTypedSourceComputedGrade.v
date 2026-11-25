(** The graded classifier of an original application needs only the codomain
    singleton call, even when its function is itself computed. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationClosure ArithmeticIdentityReplaceSetup ArithmeticTypedSourceGradeCertificate ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceApplicationDispatch ArithmeticTypedSourceWorkerSelection ArithmeticTypedSourceNeutralWorker ArithmeticTypedSourceBetaRule ArithmeticTypedSingleSetup ArithmeticTypedSourceSuppliedApplication ArithmeticTypedSourceWorkerTransfer ArithmeticTypedSourcePrefixAgreement ArithmeticFusedWorkerRow ArithmeticFusedWorkerStep ArithmeticFusedDataEnvironment ArithmeticTypedLiftSetup.
Module ArithmeticTypedSourceComputedGrade.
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






Local Abbreviation act:=ArithmeticTypedSourceApplicationCases.act.
Local Abbreviation node:=ArithmeticTypedSourceApplicationCases.node.
Local Abbreviation room:=ArithmeticTypedSourceSuppliedApplication.lambda_room.
Local Abbreviation grade:=ArithmeticTypedSourceGradeCertificate.grade.
Local Abbreviation result:=ArithmeticTypedSourceNeutralWorker.result.
Definition values P (p w:nat->term) q:=
 ArithmeticTypedSourceImageApplication.values P (p 0) (p 1) (p 2) (p 4) (p 6) (p 7)
 (node q (w 0) (w 1)) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 10) (w 11)
 (w 12) (w 13) (w 14) (w 15) (w 16) (w 17).
Definition input P Q W R (p w:nat->term) q s K Z:=And (conditions P) (And (conditions Q)
 (And (model W R (Succ W)) (And (Le W (syntax_bound P)) (And (fact R (Succ W) Substitute [Zero;p 4;p 7;s])
 (And (values P p w q) (And (Le (w 17) K) (room P Q (p 0) (p 2) (p 4) (p 7) (w 2) Z))))))).
Lemma input_rename P Q W R p w q s K Z f:rename_formula f (input P Q W R p w q s K Z)=
 input (rename_parameters f P) (rename_parameters f Q) (rename_term f W) (rename_term f R) (act f p) (act f w) q (rename_term f s) (rename_term f K) (rename_term f Z).
Proof. unfold input,values,ArithmeticTypedSourceSuppliedApplication.lambda_room,ArithmeticTypedSourceSubstituteReadback.limit,act;cbn [rename_formula].
 rewrite !conditions_rename,model_rename,fact_rename,ArithmeticTypedSourceImageApplication.values_rename,ArithmeticTypedSourceApplicationCases.node_rename,
 ArithmeticTypedSourceBetaRule.allowance_rename,ArithmeticTypedSourceSingletonReadback.covers_rename,!ArithmeticTypedSourceLambda.fits_rename,ArithmeticTypedSourceSubstituteReadback.scope_heads_rename,ArithmeticTypedSourceSubstituteReadback.heads_rename,!ArithmeticVariableListBounds.limit_rename,
 ArithmeticPolynomialWorkerScope.capacity_rename,ArithmeticFusedDomainQuotation.capacity_rename;reflexivity.
Qed.
Local Ltac front H X:=pose proof (and_left _ _ _ H) as X;apply and_right in H.
Definition from_value G P Q W R p w q s K Z r T0 (H:derives G (input P Q W R p w q s K Z))
 (BT:derives G (Le T0 Z))
 (WORK:derives G (ArithmeticTypedSourceNeutralWorker.value P r (p 0) (p 1) (w 11) (w 2) (w 16) T0)):
 derives G (grade Q (p 0) (p 1) s K).
Proof.
 front H MP;front H MQ;front H MO;front H CW;front H OS;front H X;front H BK.
 front H CA;front H CC;front H SC;front H HH;front H BO;front H BW;front H BS;front H BQ.
 pose proof (ArithmeticTypedSourceApplicationClosure.inclusion _ _ _ _ _ MP CA) as IN.
 apply and_right in X;front X RC;apply and_right in X;front X IU.
 pose proof (ArithmeticTypedSourceImages.reading _ _ _ _ _ _ _ _ _ IU) as RX.
 front WORK SUB.
 eapply (ArithmeticTypedSourceGradeCertificate.quoted G Q Z (p 0) (p 1) s T0 (w 16) (w 17) K);[exact MQ| |exact BK| | | |exact BS|exact BQ|exact H|exact BT].
 - eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ IN);eapply and_left;eapply and_right;exact X.
 - eapply (ArithmeticTypedSourceSubstituteReadback.classifier G P Q W R r (p 0) (p 4) (p 7) s (w 2) (w 5) (w 13) (w 11) T0);[|exact BO|exact BW].
   do 9 (apply and_intro;[assumption|]);exact SUB.
 - eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ Typing _ IN);eapply and_left;exact WORK.
 - eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ Normal _ IN);eapply and_right;exact WORK.
Defined.
Definition from_result G P Q W R p w q s K Z r (X:derives G (input P Q W R p w q s K Z))
 (WORK:derives G (result P Z r (p 0) (p 1) (w 11) (w 2) (w 16))):derives G (grade Q (p 0) (p 1) s K).
Proof.
 pose proof (renaming _ _ Datatypes.S X) as PX;rewrite input_rename in PX.
 eapply ex_elim;[exact WORK|];unfold shift_formula;rewrite ArithmeticTypedSourceGradeCertificate.grade_rename.
 eapply (from_value _ _ _ _ _ (act Datatypes.S p) (act Datatypes.S w) q _ _ _ (shift_term r) (Var 0));
 [apply under;exact PX|eapply and_left;apply here|eapply and_right;apply here].
Defined.
Theorem from_worker G H P Q W R (p w:nat->term) q s K E J B Z
 (BASE:derives G (ArithmeticTypedSourceSuppliedApplication.common H P Q W R (p 4) (p 7) s))
 (D:derives G (ArithmeticTypedSourceApplicationCases.data (ArithmeticTypedSingleSetup.source H) p q w))
 (AG:derives G (ArithmeticTypedSourcePrefixAgreement.agree (ArithmeticTypedSingleSetup.source H) (p 0) (p 1) E))
 (GR:derives G (grade (ArithmeticTypedSingleSetup.source H) (p 0) E (pi (p 6) (p 7)) K))
 (ID:derives G (Le (w 15) (ArithmeticIdentityReplaceSetup.syntax_bound (ArithmeticTypedSingleSetup.identity H))))
 (ROW:derives G (ArithmeticFusedWorkerRow.row (ArithmeticTypedSingleSetup.new_source H) (ArithmeticTypedSingleSetup.target H) J B (w 15)))
 (DC:derives G (ArithmeticFusedWorkerRow.data J (w 11) (sort (w 16)) (ArithmeticFusedDataEnvironment.limit (p 0) (p 1) (w 10) (w 2))))
 (RC:derives G (ArithmeticFusedWorkerStep.reset_room (ArithmeticTypedSingleSetup.target H) B (w 15) (p 0) (p 1) (w 11) (sort (w 16)) (w 2)))
 (QH:derives G (Le (ArithmeticFusedWorkerStep.sub (w 15) (p 0) (w 11) (w 2) B) (worker_bound (ArithmeticTypedSingleSetup.target H))))
 (BZ:derives G (Le B Z)) (ROOM:derives G (room P Q (p 0) (p 2) (p 4) (p 7) (w 2) Z)):
 derives G (And (Le (Succ (w 15)) K) (grade Q (p 0) (p 1) s K)).
Proof.
 front BASE MH;front BASE EX;front BASE INC;front BASE MQ;front BASE MO;front BASE CW.
 pose proof (ArithmeticTypedLiftSetup.source_model _ _ (ArithmeticTypedSingleSetup.models _ _ MH)) as MS.
 pose proof (ArithmeticTypedSourceGradeCertificate.product _ _ p w q E K MS AG D GR) as LK.
 apply and_intro;[eapply and_left;exact LK|].
 pose proof (and_left _ _ _ D) as X.
 pose proof (ArithmeticTypedSourceWorkerSelection.neutral G H J B (p 0) (p 1) (p 2) (p 4) (p 6) (p 7) (node q (w 0) (w 1)) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 10) (w 11) (w 12) (w 13) (w 14) (w 15) (w 16) (w 17) MH X ID ROW DC RC QH) as WK.
 eapply (from_result G P Q W R p w q s K Z (w 15));[|eapply ArithmeticTypedSourceWorkerTransfer.neutral;[exact EX|exact BZ|exact WK]].
 apply and_intro;[eapply and_left;eapply and_right;exact EX|apply and_intro;[exact MQ|apply and_intro;[exact MO|apply and_intro;[exact CW|apply and_intro;[exact BASE|]]]]].
 apply and_intro;[unfold values;eapply ArithmeticTypedSourceWorkerTransfer.images;[exact INC|exact X]|apply and_intro;[eapply and_right;exact LK|exact ROOM]].
Qed.
End ArithmeticTypedSourceComputedGrade.
Print Assumptions ArithmeticTypedSourceComputedGrade.from_worker.
