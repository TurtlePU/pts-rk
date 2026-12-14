(** Recover the beta parent from three ordinary source packets after
    the binder's domain point has fixed the extended context. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceSuppliedApplication ArithmeticRigidReadback ArithmeticTypingContext ArithmeticTypedSingleOperations ArithmeticTypedLiftSetup ArithmeticFusedBetaReset.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceSuppliedBeta ArithmeticTypedSourceApplicationDispatch ArithmeticTypedSourceApplicationCases.
Module ArithmeticTypedSourceBetaDispatch.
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
(** The ambient tuple records n,D,A,B,t,u,a,av,b,bv,s,res. *)
Definition answer Q (p:fs):=ArithmeticSourceEqualityPackets.equality Q (p 0) (p 1) (binary TApp (lam (p 2) (p 4)) (p 5)) (p 11) (p 10).
Lemma answer_rename Q p f:rename_formula f (answer Q p)=answer (rename_parameters f Q) (ArithmeticTypedSourceApplicationCases.act f p).
Proof. unfold answer,ArithmeticTypedSourceApplicationCases.act,lam;rewrite ArithmeticSourceEqualityPackets.equality_rename,!binary_rename;reflexivity. Qed.
Definition domain P (p wa:fs):=ArithmeticSourceEqualityPackets.left_point P (p 0) (p 1) (p 2) (sort (p 6)) wa.
Definition cod P (p wa wc:fs):=ArithmeticSourceEqualityPackets.left_point P (Succ (p 0)) (ext (p 1) (wa 7)) (p 3) (sort (p 8)) wc.
Definition body P (p wa wt:fs):=ArithmeticSourceEqualityPackets.left_point P (Succ (p 0)) (ext (p 1) (wa 7)) (p 4) (p 3) wt.
Definition argument P (p wx:fs):=ArithmeticSourceEqualityPackets.left_point P (p 0) (p 1) (p 5) (p 2) wx.
Definition start H0 P Q W0 O (p wa:fs):=And (ArithmeticTypedSourceSuppliedApplication.common H0 P Q W0 O (p 5) (p 3) (p 10))
 (And (fact O (Succ W0) Substitute [Zero;p 5;p 4;p 11])
 (And (nat_value (ArithmeticTypedSingleSetup.source H0) (p 6) (p 7)) (And (nat_value (ArithmeticTypedSingleSetup.source H0) (p 8) (p 9)) (domain (ArithmeticTypedSingleSetup.source H0) p wa)))).
Lemma start_rename H0 P Q W0 O p wa f:rename_formula f (start H0 P Q W0 O p wa)=start (ArithmeticTypedSingleSetup.rename_parameters f H0)
 (rename_parameters f P) (rename_parameters f Q) (rename_term f W0) (rename_term f O) (ArithmeticTypedSourceApplicationCases.act f p) (ArithmeticTypedSourceApplicationCases.act f wa).
Proof. unfold start,domain,ArithmeticSourceEqualityPackets.left_point,nat_value,sort,ArithmeticTypedSourceApplicationCases.act;cbn [rename_formula];rewrite ArithmeticTypedSourceApplicationDispatch.common_rename,!fact_rename,ArithmeticTypedSourceImages.point_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma cod_rename P p wa wc f:rename_formula f (cod P p wa wc)=cod (rename_parameters f P) (ArithmeticTypedSourceApplicationCases.act f p) (ArithmeticTypedSourceApplicationCases.act f wa) (ArithmeticTypedSourceApplicationCases.act f wc).
Proof. unfold cod,ArithmeticSourceEqualityPackets.left_point,sort,ext,ArithmeticTypedSourceApplicationCases.act;rewrite ArithmeticTypedSourceImages.point_rename,ArithmeticArgumentPruning.unary_rename,binary_rename;reflexivity. Qed.
Lemma body_rename P p wa wt f:rename_formula f (body P p wa wt)=body (rename_parameters f P) (ArithmeticTypedSourceApplicationCases.act f p) (ArithmeticTypedSourceApplicationCases.act f wa) (ArithmeticTypedSourceApplicationCases.act f wt).
Proof. unfold body,ArithmeticSourceEqualityPackets.left_point,ext,ArithmeticTypedSourceApplicationCases.act;rewrite ArithmeticTypedSourceImages.point_rename,binary_rename;reflexivity. Qed.
Lemma arg_rename P p wx f:rename_formula f (argument P p wx)=argument (rename_parameters f P) (ArithmeticTypedSourceApplicationCases.act f p) (ArithmeticTypedSourceApplicationCases.act f wx).
Proof. unfold argument,ArithmeticSourceEqualityPackets.left_point,ArithmeticTypedSourceApplicationCases.act;rewrite ArithmeticTypedSourceImages.point_rename;reflexivity. Qed.
Definition need H0 P Q (p wa wc wt wx:fs) J0 B0 M:=And (Le (p 7) (ArithmeticIdentityReplaceSetup.syntax_bound (ArithmeticTypedSingleSetup.identity H0)))
 (And (ArithmeticFusedWorkerRow.row (ArithmeticTypedSingleSetup.new_source H0) (ArithmeticTypedSingleSetup.target H0) J0 B0 (p 7))
 (And (ArithmeticFusedWorkerRow.data J0 (wt 7) (wc 7) (ArithmeticFusedDataEnvironment.limit (p 0) (p 1) (wa 7) (wx 7)))
 (And (ArithmeticFusedWorkerRow.data J0 (wc 7) (sort (p 8)) (ArithmeticFusedDataEnvironment.limit (p 0) (p 1) (wa 7) (wx 7)))
 (And (ArithmeticFusedWorkerStep.reset_room (ArithmeticTypedSingleSetup.target H0) B0 (p 7) (p 0) (p 1) (wt 7) (wc 7) (wx 7))
 (And (ArithmeticFusedWorkerStep.reset_room (ArithmeticTypedSingleSetup.target H0) B0 (p 7) (p 0) (p 1) (wc 7) (sort (p 8)) (wx 7))
 (And (ArithmeticFusedWorkerStep.guards (ArithmeticTypedSingleSetup.target H0) B0 (p 7) (p 0) (wa 7) (wt 7) (wc 7) (wx 7))
 (And (Le B0 M) (ArithmeticTypedSourceSuppliedBeta.readback_room P Q (p 0) (p 2) (p 4) (p 5) (wx 7) (p 3) (wa 5) (wt 5) (wa 7) (wt 7) M)))))))).
Definition fund H0 P Q p wa wc wt wx lim:=ArithmeticBoundedQuantifierBlocks.exists_block 3 lim
 (need (ArithmeticTypedSingleSetup.up_parameters 3 H0) (up_parameters 3 P) (up_parameters 3 Q)
 (ArithmeticTypedSourceApplicationCases.lifts0 3 p) (ArithmeticTypedSourceApplicationCases.lifts0 3 wa) (ArithmeticTypedSourceApplicationCases.lifts0 3 wc) (ArithmeticTypedSourceApplicationCases.lifts0 3 wt) (ArithmeticTypedSourceApplicationCases.lifts0 3 wx) (Var 2) (Var 1) (Var 0)).
Definition arg_support H0 P Q p wa wc wt lim:=ArithmeticBoundedQuantifierBlocks.alls 8 (bound (ArithmeticTypedSingleSetup.source H0))
 (Imp (argument (up_parameters 8 (ArithmeticTypedSingleSetup.source H0)) (ArithmeticTypedSourceApplicationCases.lifts0 8 p) Var)
 (fund (ArithmeticTypedSingleSetup.up_parameters 8 H0) (up_parameters 8 P) (up_parameters 8 Q) (ArithmeticTypedSourceApplicationCases.lifts0 8 p) (ArithmeticTypedSourceApplicationCases.lifts0 8 wa) (ArithmeticTypedSourceApplicationCases.lifts0 8 wc) (ArithmeticTypedSourceApplicationCases.lifts0 8 wt) Var (up 8 lim))).
Definition body_support H0 P Q p wa wc lim:=ArithmeticBoundedQuantifierBlocks.alls 8 (bound (ArithmeticTypedSingleSetup.source H0))
 (Imp (body (up_parameters 8 (ArithmeticTypedSingleSetup.source H0)) (ArithmeticTypedSourceApplicationCases.lifts0 8 p) (ArithmeticTypedSourceApplicationCases.lifts0 8 wa) Var)
 (arg_support (ArithmeticTypedSingleSetup.up_parameters 8 H0) (up_parameters 8 P) (up_parameters 8 Q) (ArithmeticTypedSourceApplicationCases.lifts0 8 p) (ArithmeticTypedSourceApplicationCases.lifts0 8 wa) (ArithmeticTypedSourceApplicationCases.lifts0 8 wc) Var (up 8 lim))).
Definition support H0 P Q p wa lim:=ArithmeticBoundedQuantifierBlocks.alls 8 (bound (ArithmeticTypedSingleSetup.source H0))
 (Imp (cod (up_parameters 8 (ArithmeticTypedSingleSetup.source H0)) (ArithmeticTypedSourceApplicationCases.lifts0 8 p) (ArithmeticTypedSourceApplicationCases.lifts0 8 wa) Var)
 (body_support (ArithmeticTypedSingleSetup.up_parameters 8 H0) (up_parameters 8 P) (up_parameters 8 Q) (ArithmeticTypedSourceApplicationCases.lifts0 8 p) (ArithmeticTypedSourceApplicationCases.lifts0 8 wa) Var (up 8 lim))).
Definition ready G H0 P Q W0 O (p wa wc wt wx:fs) J0 B0 M (HR:derives G (start H0 P Q W0 O p wa))
 (HC:derives G (cod (ArithmeticTypedSingleSetup.source H0) p wa wc)) (HT:derives G (body (ArithmeticTypedSingleSetup.source H0) p wa wt)) (HX:derives G (argument (ArithmeticTypedSingleSetup.source H0) p wx))
 (N:derives G (need H0 P Q p wa wc wt wx J0 B0 M)):derives G (answer Q p).
Proof.
 pose proof (and_left _ _ _ HR) as BASE;apply and_right in HR;pose proof (and_left _ _ _ HR) as SUB;apply and_right in HR.
 pose proof (and_left _ _ _ HR) as NA;apply and_right in HR;pose proof (and_left _ _ _ HR) as NB;pose proof (and_right _ _ _ HR) as HA.
 eapply (ArithmeticTypedSourceSuppliedBeta.beta G H0 P Q W0 O (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) wa wc wt wx (p 10) (p 11) J0 B0 M);
 [exact BASE|exact SUB|exact NA|exact NB|exact HA|exact HC|exact HT|exact HX| | | | | | | | |].
 - eapply and_left;exact N.
 - eapply and_left;do 1 eapply and_right;exact N.
 - eapply and_left;do 2 eapply and_right;exact N.
 - eapply and_left;do 3 eapply and_right;exact N.
 - eapply and_left;do 4 eapply and_right;exact N.
 - eapply and_left;do 5 eapply and_right;exact N.
 - eapply and_left;do 6 eapply and_right;exact N.
 - eapply and_left;do 7 eapply and_right;exact N.
 - do 8 eapply and_right;exact N.
Defined.
Definition funded G H0 P Q W0 O (p wa wc wt wx:fs) lim (HR:derives G (start H0 P Q W0 O p wa))
 (HC:derives G (cod (ArithmeticTypedSingleSetup.source H0) p wa wc)) (HT:derives G (body (ArithmeticTypedSingleSetup.source H0) p wa wt)) (HX:derives G (argument (ArithmeticTypedSingleSetup.source H0) p wx))
 (F0:derives G (fund H0 P Q p wa wc wt wx lim)):derives G (answer Q p).
Proof.
 pose proof (push 3 lim G _ HR) as PHR;unfold raise in PHR;rewrite start_rename in PHR.
 pose proof (push 3 lim G _ HC) as PHC;unfold raise in PHC;rewrite cod_rename in PHC.
 pose proof (push 3 lim G _ HT) as PHT;unfold raise in PHT;rewrite body_rename in PHT.
 pose proof (push 3 lim G _ HX) as PHX;unfold raise in PHX;rewrite arg_rename in PHX.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact F0];unfold raise;rewrite answer_rename.
 eapply (ready _ (ArithmeticTypedSingleSetup.up_parameters 3 H0) (up_parameters 3 P) _ (up 3 W0) (up 3 O) _ (ArithmeticTypedSourceApplicationCases.lifts0 3 wa) (ArithmeticTypedSourceApplicationCases.lifts0 3 wc) (ArithmeticTypedSourceApplicationCases.lifts0 3 wt) (ArithmeticTypedSourceApplicationCases.lifts0 3 wx) (Var 2) (Var 1) (Var 0));
 [apply under;exact PHR|apply under;exact PHC|apply under;exact PHT|apply under;exact PHX|apply here].
Defined.
Definition select_arg G H0 P Q W0 O (p wa wc wt:fs) lim (HR:derives G (start H0 P Q W0 O p wa))
 (HC:derives G (cod (ArithmeticTypedSingleSetup.source H0) p wa wc))
 (HT:derives G (body (ArithmeticTypedSingleSetup.source H0) p wa wt))
 (HX:derives G (ArithmeticTypedSourceImages.packet (ArithmeticTypedSingleSetup.source H0) (p 0) (p 1) (p 5) (p 2)))
 (F0:derives G (arg_support H0 P Q p wa wc wt lim)):derives G (answer Q p).
Proof.
 pose proof (push 8 (bound (ArithmeticTypedSingleSetup.source H0)) G _ HR) as PHR;unfold raise in PHR;rewrite start_rename in PHR.
 pose proof (push 8 (bound (ArithmeticTypedSingleSetup.source H0)) G _ HC) as PHC;unfold raise in PHC;rewrite cod_rename in PHC.
 pose proof (push 8 (bound (ArithmeticTypedSingleSetup.source H0)) G _ HT) as PHT;unfold raise in PHT;rewrite body_rename in PHT.
 pose proof (ArithmeticBoundedQuantifierBlocks.fresh 8 (bound (ArithmeticTypedSingleSetup.source H0)) G _ F0) as PR.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HX];unfold raise;rewrite answer_rename.
 eapply (funded _ (ArithmeticTypedSingleSetup.up_parameters 8 H0) (up_parameters 8 P) _ (up 8 W0) (up 8 O) _ (ArithmeticTypedSourceApplicationCases.lifts0 8 wa) (ArithmeticTypedSourceApplicationCases.lifts0 8 wc) (ArithmeticTypedSourceApplicationCases.lifts0 8 wt) Var (up 8 lim)).
 - apply under;exact PHR.
 - apply under;exact PHC.
 - apply under;exact PHT.
 - apply here.
 - eapply imp_elim;[apply under;exact PR|apply here].
Defined.
Definition select_body G H0 P Q W0 O (p wa wc:fs) lim (HR:derives G (start H0 P Q W0 O p wa))
 (HC:derives G (cod (ArithmeticTypedSingleSetup.source H0) p wa wc))
 (HT:derives G (ArithmeticTypedSourceImages.packet (ArithmeticTypedSingleSetup.source H0) (Succ (p 0)) (ext (p 1) (wa 7)) (p 4) (p 3)))
 (HX:derives G (ArithmeticTypedSourceImages.packet (ArithmeticTypedSingleSetup.source H0) (p 0) (p 1) (p 5) (p 2)))
 (F0:derives G (body_support H0 P Q p wa wc lim)):derives G (answer Q p).
Proof.
 pose proof (push 8 (bound (ArithmeticTypedSingleSetup.source H0)) G _ HR) as PHR;unfold raise in PHR;rewrite start_rename in PHR.
 pose proof (push 8 (bound (ArithmeticTypedSingleSetup.source H0)) G _ HC) as PHC;unfold raise in PHC;rewrite cod_rename in PHC.
 pose proof (push 8 (bound (ArithmeticTypedSingleSetup.source H0)) G _ HX) as PHX;unfold raise in PHX;rewrite ArithmeticTypedSourceImages.packet_rename in PHX.
 pose proof (ArithmeticBoundedQuantifierBlocks.fresh 8 (bound (ArithmeticTypedSingleSetup.source H0)) G _ F0) as PR.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HT];unfold raise;rewrite answer_rename.
 eapply (select_arg _ (ArithmeticTypedSingleSetup.up_parameters 8 H0) (up_parameters 8 P) _ (up 8 W0) (up 8 O) _ (ArithmeticTypedSourceApplicationCases.lifts0 8 wa) (ArithmeticTypedSourceApplicationCases.lifts0 8 wc) Var (up 8 lim)).
 - apply under;exact PHR.
 - apply under;exact PHC.
 - apply here.
 - apply under;exact PHX.
 - eapply imp_elim;[apply under;exact PR|apply here].
Defined.
Definition beta G H0 P Q W0 O (p wa:fs) lim (HR:derives G (start H0 P Q W0 O p wa))
 (HC:derives G (ArithmeticTypedSourceImages.packet (ArithmeticTypedSingleSetup.source H0) (Succ (p 0)) (ext (p 1) (wa 7)) (p 3) (sort (p 8))))
 (HT:derives G (ArithmeticTypedSourceImages.packet (ArithmeticTypedSingleSetup.source H0) (Succ (p 0)) (ext (p 1) (wa 7)) (p 4) (p 3)))
 (HX:derives G (ArithmeticTypedSourceImages.packet (ArithmeticTypedSingleSetup.source H0) (p 0) (p 1) (p 5) (p 2)))
 (F0:derives G (support H0 P Q p wa lim)):derives G (answer Q p).
Proof.
 pose proof (push 8 (bound (ArithmeticTypedSingleSetup.source H0)) G _ HR) as PHR;unfold raise in PHR;rewrite start_rename in PHR.
 pose proof (push 8 (bound (ArithmeticTypedSingleSetup.source H0)) G _ HT) as PHT;unfold raise in PHT;rewrite ArithmeticTypedSourceImages.packet_rename in PHT.
 unfold ext in PHT;rewrite binary_rename in PHT.
 pose proof (push 8 (bound (ArithmeticTypedSingleSetup.source H0)) G _ HX) as PHX;unfold raise in PHX;rewrite ArithmeticTypedSourceImages.packet_rename in PHX.
 pose proof (ArithmeticBoundedQuantifierBlocks.fresh 8 (bound (ArithmeticTypedSingleSetup.source H0)) G _ F0) as PR.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HC];unfold raise;rewrite answer_rename.
 eapply (select_body _ (ArithmeticTypedSingleSetup.up_parameters 8 H0) (up_parameters 8 P) _ (up 8 W0) (up 8 O) _ (ArithmeticTypedSourceApplicationCases.lifts0 8 wa) Var (up 8 lim)).
 - apply under;exact PHR.
 - apply here.
 - apply under;exact PHT.
 - apply under;exact PHX.
 - eapply imp_elim;[apply under;exact PR|apply here].
Defined.
End ArithmeticTypedSourceBetaDispatch.
Print Assumptions ArithmeticTypedSourceBetaDispatch.beta.
