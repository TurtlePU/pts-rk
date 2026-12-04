(** The worker provider only has to fund actual application rows whose rank
    fits the source-tree bound. The grade of its function child discharges this guard. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticSourceEqualityPackets ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction ArithmeticTypedSourceImagePrefix ArithmeticSourceCommonImages ArithmeticTypedSourceApplicationWindow ArithmeticTypedSourceFunctionHeads ArithmeticLookupFunctionality ArithmeticTypedSourceGradeWindow ArithmeticTypedSourceGradeUse ArithmeticSourceLocations ArithmeticSourcePacketAccess ArithmeticSourceJudgmentFields.
Module ArithmeticTypedSourceBoundedSupport.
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

Definition same_context G P n D (M:derives G (conditions P)):derives G (ArithmeticTypedSourcePrefixAgreement.agree P n D D).
Proof.
 pose proof (push 3 (syntax_bound P) G _ M) as MM;unfold raise in MM;rewrite conditions_rename in MM.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
 eapply ArithmeticLookupFunctionality.lookup_unique;[apply original_model;do 3 apply under;exact MM|apply under,here|apply here].
Defined.
Definition limited H P Q p q lim K:=
 ArithmeticBoundedQuantifierBlocks.alls 18 (bound (ArithmeticTypedSingleSetup.source H))
 (Imp (ArithmeticTypedSourceApplicationCases.data (up_parameters 18 (ArithmeticTypedSingleSetup.source H))
 (ArithmeticTypedSourceApplicationCases.lifts0 18 p) q Var) (Imp (Le (Succ (Var 15)) (up 18 K))
 (ArithmeticTypedSourceApplicationDispatch.fund (ArithmeticTypedSingleSetup.up_parameters 18 H) (up_parameters 18 P) (up_parameters 18 Q)
 (ArithmeticTypedSourceApplicationCases.lifts0 18 p) q Var (up 18 lim)))).
Definition restore G H P Q p q lim K (MH:derives G (ArithmeticTypedSingleSetup.conditions H))
 (GR:derives G (grade (ArithmeticTypedSingleSetup.source H) (p 0) (p 1) (pi (p 6) (p 7)) K))
 (S:derives G (limited H P Q p q lim K)):
 derives G (ArithmeticTypedSourceApplicationDispatch.support H P Q p q lim).
Proof.
 pose proof (ArithmeticTypedLiftSetup.source_model _ _ (ArithmeticTypedSingleSetup.models _ _ MH)) as MS.
 pose proof (push 18 (bound (ArithmeticTypedSingleSetup.source H)) G _ MS) as MM;unfold raise in MM;rewrite conditions_rename in MM.
 pose proof (push 18 (bound (ArithmeticTypedSingleSetup.source H)) G _ GR) as GG;unfold raise in GG;rewrite ArithmeticTypedSourceGradeCertificate.grade_rename in GG;unfold pi in GG;rewrite binary_rename in GG.
 pose proof (ArithmeticBoundedQuantifierBlocks.fresh 18 (bound (ArithmeticTypedSingleSetup.source H)) G _ S) as F.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply imp_elim;[eapply imp_elim;[apply under;exact F|apply here]|].
 eapply and_left;eapply (ArithmeticTypedSourceGradeCertificate.product _ _ (ArithmeticTypedSourceApplicationCases.lifts0 18 p) Var q);
 [apply under;exact MM|apply same_context;apply under;exact MM|apply here|apply under;exact GG].
Defined.
Definition provision G (e:nat->term) src dst (p:nat->term) K:=forall Goal,
 (forall J rho H P lim,ArithmeticSourceModelWitnesses.extends G J rho->
 derives J (ArithmeticTypedSourceApplicationWindow.model_frame (rename_parameters rho src) H P (rename_parameters rho dst) (rename_term rho (e 0)))->
 (forall k,derives J (limited H P (rename_parameters rho dst) (act rho p) (ArithmeticTypedSourceFunctionHeads.mode k) lim (rename_term rho K)))->
 derives J (rename_formula rho Goal))->derives G Goal.
Definition usable G e src dst p K (GR:derives G (grade src (p 0) (p 1) (pi (p 6) (p 7)) K))
 (HP:provision G e src dst p K):ArithmeticTypedSourceApplicationWindow.provision G e src dst p.
Proof.
 intros Goal C;eapply HP;intros J f H P lim m F S.
 pose proof (m _ GR) as GG;rewrite ArithmeticTypedSourceGradeCertificate.grade_rename in GG;unfold pi in GG;rewrite binary_rename in GG.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ F))) as INC.
 eapply C;[exact m|exact F|];intros k;eapply restore;[eapply and_left;exact F| |apply S].
 eapply ArithmeticTypedSourceGradeCertificate.transfer;[exact INC|apply reflexive|exact GG].
Defined.
Definition application G (e:nat->term) src dst (p:nat->term) s K
 (MR:ArithmeticSourceTreeInduction.certificate G e) (SU:derives G (fact (e 1) (Succ (e 0)) Substitute [Zero;p 4;p 7;s]))
 (HF:derives G (ArithmeticSourceEqualityPackets.equality src (p 0) (p 1) (p 2) (p 3) (pi (p 6) (p 7))))
 (HX:derives G (ArithmeticSourceEqualityPackets.equality src (p 0) (p 1) (p 4) (p 5) (p 6)))
 (GR:derives G (grade src (p 0) (p 1) (pi (p 6) (p 7)) K)) (HP:provision G e src dst p K):
 derives G (ArithmeticTypedSourceApplicationDispatch.out dst p s).
Proof. eapply ArithmeticTypedSourceApplicationWindow.finish;[exact MR|exact SU|exact HF|exact HX|eapply usable;[exact GR|exact HP]]. Defined.

Definition from_child G b (e:nat->term) a m d z C (p:nat->term) dst s
 (MR:ArithmeticSourceTreeInduction.certificate G e) (CAP:derives G (Le (ArithmeticTermTowerBounds.iterate 177 d) (e 0)))
 (CH:derives G (ArithmeticSourcePremiseInduction.child ArithmeticTypedSourceGradeWindow.template e d
   (ArithmeticSourcePacketAccess.claim b z C (p 2) (p 3) (pi (p 6) (p 7)))))
 (SG:derives G (ArithmeticSourceLocations.supplied e)) (FI:derives G (ArithmeticSourceLocations.begins e a)) (MI:derives G (ArithmeticSourceLocations.ends e m))
 (SL:derives G (Le (Add (ArithmeticSourceLocations.index a) d) (ArithmeticSourceLocations.index m)))
 (PX:derives G (And (fact (e 1) (Succ (e 0)) Natural [z;p 0]) (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (ArithmeticSourceLocations.at_model a) (p 0) C (p 1))))
 (NB:derives G (Le (p 0) (e 2))) (DB:derives G (Le (p 1) (e 2)))
 (SU:derives G (fact (e 1) (Succ (e 0)) Substitute [Zero;p 4;p 7;s]))
 (HF:derives G (ArithmeticSourceEqualityPackets.equality (ArithmeticSourceLocations.at_model m) (p 0) (p 1) (p 2) (p 3) (pi (p 6) (p 7))))
 (HX:derives G (ArithmeticSourceEqualityPackets.equality (ArithmeticSourceLocations.at_model m) (p 0) (p 1) (p 4) (p 5) (p 6)))
 (HP:provision G e (ArithmeticSourceLocations.at_model m) dst p d):
 derives G (ArithmeticTypedSourceApplicationDispatch.out dst p s).
Proof.
 eapply application;[exact MR|exact SU|exact HF|exact HX| |exact HP].
 eapply (ArithmeticTypedSourceGradeUse.request G b e (ArithmeticSourceLocations.view a m (p 0) (p 1)) d z C (p 2) (p 3)).
 - exact CAP.
 - exact CH.
 - eapply ArithmeticSourceLocations.field_bounds;[eapply and_left;exact FI|eapply and_left;exact MI|exact NB|exact DB].
 - exact SL.
 - eapply ArithmeticSourceLocations.observed_model;[exact FI|exact MI|exact SG].
 - exact PX.
Defined.
End ArithmeticTypedSourceBoundedSupport.
Print Assumptions ArithmeticTypedSourceBoundedSupport.application.
Print Assumptions ArithmeticTypedSourceBoundedSupport.from_child.
