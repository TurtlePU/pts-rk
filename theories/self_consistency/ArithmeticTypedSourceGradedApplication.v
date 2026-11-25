(** Both endpoints of the original application rule share the exact graded
    classifier obtained from its one bounded codomain singleton. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBetaRule ArithmeticTypedSourceImageApplication.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceWorkerTransfer ArithmeticTypedSourceWorkerSelection
 ArithmeticTypedSourceLambdaHeadRule ArithmeticTypedSourceNeutralRule ArithmeticTypedSourceNeutralEquality
 ArithmeticTypedSingleSetup ArithmeticIdentityReplaceSetup ArithmeticFusedWorkerRow ArithmeticFusedWorkerStep
 ArithmeticFusedDataEnvironment ArithmeticTypedSourceNeutralWorker ArithmeticWorkerTransportNeutral ArithmeticSubstitutionModelRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticTypedLiftSetup ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceApplicationChildren
 ArithmeticTypedSourceSuppliedApplication.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationDispatch ArithmeticTypedSourceBoundedSupport ArithmeticTypedSourceGradeCertificate ArithmeticTypedSourceComputedGrade ArithmeticTypedSourceFunctionHeads ArithmeticTypedSourceApplicationWindow ArithmeticLookupFunctionality ArithmeticTypedSourceGradeUse ArithmeticSourceCommonImages ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticSourceLocations ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction.
Module ArithmeticTypedSourceGradedApplication.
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




























Local Abbreviation fs:=(nat->term).
Local Abbreviation grade:=ArithmeticTypedSourceGradeCertificate.grade.
Local Abbreviation need:=ArithmeticTypedSourceApplicationDispatch.need.
Local Abbreviation fund:=ArithmeticTypedSourceApplicationDispatch.fund.
Local Abbreviation support:=ArithmeticTypedSourceApplicationDispatch.support.
Local Abbreviation common_rename:=ArithmeticTypedSourceApplicationDispatch.common_rename.
Definition out H Q (p:fs) s:=Imp (grade (ArithmeticTypedSingleSetup.source H) (p 0) (p 1) (pi (p 6) (p 7)) (p 8))
 (grade Q (p 0) (p 1) s (p 8)).
Lemma out_rename H Q p s f:rename_formula f (out H Q p s)=out (ArithmeticTypedSingleSetup.rename_parameters f H) (rename_parameters f Q) (ArithmeticTypedSourceApplicationCases.act f p) (rename_term f s).
Proof. unfold out,pi;cbn [rename_formula];rewrite !ArithmeticTypedSourceGradeCertificate.grade_rename,binary_rename;reflexivity. Qed.
Local Ltac get H:=first [exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in get X].
Definition neutral_room G h P Q n D f u Cc i j x cod r M (MP:derives G (conditions P))
 (H:derives G (ArithmeticTypedSourceSuppliedApplication.neutral_room h P Q n D f u Cc i j x cod r M)):
 derives G (ArithmeticTypedSourceSuppliedApplication.lambda_room P Q n f u Cc x M).
Proof.
 pose proof (ArithmeticTypedSourceApplicationClosure.inclusion _ _ _ _ _ MP (and_left _ _ _ H)) as INC.
 do 6 (apply and_intro;[get H|]).
 apply and_intro;[eapply transitive;[|eapply and_left;do 2 eapply and_right;exact INC];get H|].
 apply and_intro;[eapply transitive;[|do 3 eapply and_right;exact INC];get H|apply forget_successor;get H].
Defined.
Definition solve G H0 P Q (p:fs) q (w:fs) W0 O s J0 B0 M
 (COMMON:derives G (ArithmeticTypedSourceSuppliedApplication.common H0 P Q W0 O (p 4) (p 7) s))
 (HX:derives G (ArithmeticTypedSourceApplicationCases.data (ArithmeticTypedSingleSetup.source H0) p q w))
 (HN:derives G (need H0 P Q p q w J0 B0 M)):derives G (out H0 Q p s).
Proof.
 pose proof (and_left _ _ _ COMMON) as MH;pose proof (ArithmeticTypedLiftSetup.source_model _ _ (ArithmeticTypedSingleSetup.models _ _ MH)) as MS.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ COMMON)))) as MP.
 pose proof (and_left _ _ _ HN) as ID;apply and_right in HN;pose proof (and_left _ _ _ HN) as ROW;apply and_right in HN.
 pose proof (and_left _ _ _ HN) as DC;apply and_right in HN;pose proof (and_left _ _ _ HN) as RC;apply and_right in HN.
 pose proof (and_left _ _ _ HN) as BM;do 2 apply and_right in HN.
 apply imp_intro;eapply and_right;eapply (ArithmeticTypedSourceComputedGrade.from_worker _ H0 P Q W0 O p w q s (p 8) (p 1) J0 B0 M);
 [apply under;exact COMMON|apply under;exact HX|apply ArithmeticTypedSourceBoundedSupport.same_context;apply under;exact MS|apply here|apply under;exact ID|apply under;exact ROW|apply under;exact DC|apply under;exact RC| |apply under;exact BM|].
 - destruct q as [h|];apply under;[eapply and_left;exact HN|eapply and_left;eapply and_right;eapply and_left;do 2 eapply and_right;exact HN].
 - destruct q as [h|];apply under;[eapply neutral_room;[exact MP|eapply and_right;exact HN]|do 3 eapply and_right;exact HN].
Defined.
Definition funded G H0 P Q (p:fs) q w W0 O s lim
 (COMMON:derives G (ArithmeticTypedSourceSuppliedApplication.common H0 P Q W0 O (p 4) (p 7) s)) (HX:derives G (ArithmeticTypedSourceApplicationCases.data (ArithmeticTypedSingleSetup.source H0) p q w))
 (HF:derives G (fund H0 P Q p q w lim)):derives G (out H0 Q p s).
Proof.
 pose proof (push 3 lim G _ COMMON) as PC;unfold raise in PC;rewrite common_rename in PC.
 pose proof (push 3 lim G _ HX) as PX;unfold raise in PX;rewrite ArithmeticTypedSourceApplicationCases.data_rename in PX.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HF];unfold raise;rewrite out_rename.
 eapply (solve _ (ArithmeticTypedSingleSetup.up_parameters 3 H0) (up_parameters 3 P) _ _ q (ArithmeticTypedSourceApplicationCases.lifts0 3 w) (up 3 W0) (up 3 O) _ (Var 2) (Var 1) (Var 0));
 [apply under;exact PC|apply under;exact PX|apply here].
Defined.
Definition selected G H0 P Q (p:fs) q W0 O s lim
 (COMMON:derives G (ArithmeticTypedSourceSuppliedApplication.common H0 P Q W0 O (p 4) (p 7) s)) (HN:derives G (ArithmeticTypedSourceApplicationCases.variant (ArithmeticTypedSingleSetup.source H0) p q))
 (FUND:derives G (support H0 P Q p q lim)):derives G (out H0 Q p s).
Proof.
 pose proof (push 18 (bound (ArithmeticTypedSingleSetup.source H0)) G _ COMMON) as PC;unfold raise in PC;rewrite common_rename in PC.
 pose proof (ArithmeticBoundedQuantifierBlocks.fresh 18 (bound (ArithmeticTypedSingleSetup.source H0)) G _ FUND) as F0.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HN];unfold raise;rewrite out_rename.
 eapply (funded _ (ArithmeticTypedSingleSetup.up_parameters 18 H0) (up_parameters 18 P) _ _ q Var (up 18 W0) (up 18 O) _ (up 18 lim)).
 - apply under;exact PC.
 - apply here.
 - eapply imp_elim;[apply under;exact F0|apply here].
Defined.
Definition dispatch G H0 P Q (p:fs) W0 O s lim
 (COMMON:derives G (ArithmeticTypedSourceSuppliedApplication.common H0 P Q W0 O (p 4) (p 7) s)) (ALL:derives G (ArithmeticTypedSourceApplicationCases.alternatives (ArithmeticTypedSingleSetup.source H0) p))
 (FUND:forall q,derives G (support H0 P Q p q lim)):derives G (out H0 Q p s).
Proof.
 eapply or_elim;[exact ALL|eapply (selected _ _ _ _ _ None);[apply under;exact COMMON|apply here|apply under;apply FUND]|].
 eapply or_elim;[apply here|eapply (selected _ _ _ _ _ (Some ArithmeticWorkerTransportNeutral.SortHead));[do 2 apply under;exact COMMON|apply here|do 2 apply under;apply FUND]|].
 eapply or_elim;[apply here|eapply (selected _ _ _ _ _ (Some ArithmeticWorkerTransportNeutral.VariableHead));[do 3 apply under;exact COMMON|apply here|do 3 apply under;apply FUND]|].
 eapply or_elim;[apply here|eapply (selected _ _ _ _ _ (Some ArithmeticWorkerTransportNeutral.ProductHead));[do 4 apply under;exact COMMON|apply here|do 4 apply under;apply FUND]|
 eapply (selected _ _ _ _ _ (Some ArithmeticWorkerTransportNeutral.ApplicationHead));[do 4 apply under;exact COMMON|apply here|do 4 apply under;apply FUND]].
Defined.
Theorem congruence G H0 P Q (p:fs) W0 O s lim
 (COMMON:derives G (ArithmeticTypedSourceSuppliedApplication.common H0 P Q W0 O (p 4) (p 7) s))
 (HF:derives G (ArithmeticSourceEqualityPackets.equality (ArithmeticTypedSingleSetup.source H0) (p 0) (p 1) (p 2) (p 3) (pi (p 6) (p 7))))
 (HU:derives G (ArithmeticSourceEqualityPackets.equality (ArithmeticTypedSingleSetup.source H0) (p 0) (p 1) (p 4) (p 5) (p 6)))
 (FUND:forall q,derives G (support H0 P Q p q lim)):derives G (out H0 Q p s).
Proof.
 pose proof (ArithmeticTypedLiftSetup.source_model G (ArithmeticTypedSingleSetup.lift_setup H0) (ArithmeticTypedSingleSetup.models G H0 (and_left _ _ _ COMMON))) as MS.
 eapply dispatch;[exact COMMON|eapply ArithmeticTypedSourceApplicationCases.split;[exact MS|eapply ArithmeticTypedSourceApplicationChildren.equality;[exact MS|exact HF|exact HU]]|exact FUND].
Qed.
Definition mark (p:fs) K i:=match i with 8=>K|_=>p i end.
Lemma mark_mode H P Q p q lim K:support H P Q (mark p K) q lim=support H P Q p q lim.
Proof. destruct q;reflexivity. Qed.
Definition finish G (e:fs) src dst (p:fs) s K
 (M:ArithmeticSourceTreeInduction.certificate G e) (SUB:derives G (fact (e 1) (Succ (e 0)) Substitute [Zero;p 4;p 7;s]))
 (LF:derives G (ArithmeticSourceEqualityPackets.equality src (p 0) (p 1) (p 2) (p 3) (pi (p 6) (p 7))))
 (LU:derives G (ArithmeticSourceEqualityPackets.equality src (p 0) (p 1) (p 4) (p 5) (p 6)))
 (GR:derives G (grade src (p 0) (p 1) (pi (p 6) (p 7)) K))
 (AV:ArithmeticTypedSourceBoundedSupport.provision G e src dst p K):derives G (grade dst (p 0) (p 1) s K).
Proof.
 apply AV;intros J f H P lim m F0 LS.
 pose proof (m _ M) as MM;rewrite model_rename in MM.
 pose proof (m _ SUB) as SU;rewrite fact_rename in SU.
 pose proof (m _ GR) as GG;rewrite ArithmeticTypedSourceGradeCertificate.grade_rename in GG;unfold pi in GG;rewrite binary_rename in GG.
 pose proof (m _ LF) as PF;rewrite ArithmeticSourceEqualityPackets.equality_rename in PF;unfold pi in PF;rewrite binary_rename in PF.
 pose proof (m _ LU) as PU;rewrite ArithmeticSourceEqualityPackets.equality_rename in PU.
 pose proof (and_left _ _ _ F0) as MH;apply and_right in F0;pose proof (and_left _ _ _ F0) as EX;apply and_right in F0;pose proof (and_left _ _ _ F0) as COV;apply and_right in F0;pose proof (and_left _ _ _ F0) as IN;apply and_right in F0.
 pose (pv:=ArithmeticTypedSourceApplicationCases.act f p);pose (pm:=mark pv (rename_term f K)).
 assert (GG1:derives J (grade (ArithmeticTypedSingleSetup.source H) (pv 0) (pv 1) (pi (pv 6) (pv 7)) (rename_term f K))) by (eapply ArithmeticTypedSourceGradeCertificate.transfer;[exact COV|apply reflexive|exact GG]).
 rewrite ArithmeticTypedSourceGradeCertificate.grade_rename. eapply imp_elim;[eapply (congruence J H P (rename_parameters f dst) pm (rename_term f (e 0)) (rename_term f (e 1)) (rename_term f s) lim)|exact GG1].
 - apply and_intro;[exact MH|apply and_intro;[exact EX|apply and_intro;[exact IN|apply and_intro;[eapply and_left;exact F0|apply and_intro;[exact MM|apply and_intro;[eapply and_right;exact F0|exact SU]]]]]].
 - eapply ArithmeticTypedSourceApplicationWindow.equality_up;[exact COV|exact PF].
 - eapply ArithmeticTypedSourceApplicationWindow.equality_up;[exact COV|exact PU].
 - intros q;unfold pm;rewrite mark_mode;eapply (ArithmeticTypedSourceFunctionHeads.complete _ _ _ _ _ _ (ArithmeticTypedLiftSetup.source_model _ _ (ArithmeticTypedSingleSetup.models _ _ MH)));intro k;eapply ArithmeticTypedSourceBoundedSupport.restore;[exact MH|exact GG1|apply LS].
Defined.
End ArithmeticTypedSourceGradedApplication.
Print Assumptions ArithmeticTypedSourceGradedApplication.finish.
