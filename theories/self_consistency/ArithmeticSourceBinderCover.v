From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.
From PTSrk.SelfConsistency Require Import ArithmeticSourceEqualityPackets ArithmeticSourcePremiseInduction ArithmeticTypedSourceImagePrefix ArithmeticTypedModelSyntax ArithmeticTypedLiftModelActions ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePacketWindow ArithmeticAdditionOrder.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyEnvironment ArithmeticWorkerBodyRows ArithmeticTermTowerBounds ArithmeticTowerFixedIteration ArithmeticTypedSourceTransfer ArithmeticTowerRowSyntax ArithmeticNumeralDeductions ArithmeticProductComparison.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowBudget ArithmeticSourcePacketAccess ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceImageBinders ArithmeticTypedSourceImageContext ArithmeticNormalizedProgram.
From PTSrk.SelfConsistency Require Import ArithmeticSourceLeafBudget ArithmeticNaturalHeadRecovery ArithmeticNaturalFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowLeaves ArithmeticSourceStructuralRules ArithmeticSourcePacketIntroduction ArithmeticSourceTreeInduction ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticBottomReadback ArithmeticSourceJudgmentFields ArithmeticSourceRootReserve.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomObservation ArithmeticSourceModelWitnesses ArithmeticTypedSourceTreeViews.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomModels ArithmeticSourceModelWitnesses ArithmeticTypedSourceLambda.
From PTSrk.SelfConsistency Require Import ArithmeticSourceLocations ArithmeticSourceBinderSchedule.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageConstruction ArithmeticAdditionAssociativity ArithmeticDomainSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageSelection ArithmeticGroundHornSyntax ArithmeticTypedSourceLambda.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageWitness.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBinderLayout ArithmeticSourceStageTriple.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBinderTrip ArithmeticSourceStageUse ArithmeticSourceCommonImages.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBinderPass.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBinderDomain ArithmeticSourceBinderHead.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBinderBody.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBinderRows.
Module ArithmeticSourceBinderCover.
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
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Import ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.

Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.

Import ArithmeticClauseInvariant.ArithmeticClauseInvariant.

Import ArithmeticSourceLocations.ArithmeticSourceLocations.

Import ArithmeticSourceStageConstruction.ArithmeticSourceStageConstruction.

Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.

Inductive constructor:=Product|Abstraction.
Definition left k (p:nat->term):=match k with Product=>pi (p 5) (p 7)|Abstraction=>lam (p 5) (p 9) end.
Definition right k (p:nat->term):=match k with Product=>pi (p 6) (p 8)|Abstraction=>lam (p 6) (p 10) end.
Definition classifier k (p:nat->term):=match k with Product=>sort (p 15)|Abstraction=>pi (p 5) (p 7) end.
Definition data k:=match k with Product=>ArithmeticSourceBinderRows.pi_data|Abstraction=>ArithmeticSourceBinderRows.lam_data end.
Definition goal k b Q (p:nat->term):=ArithmeticSourcePacketAccess.value b Q (p 2) (p 3) (left k p) (right k p) (classifier k p).
Definition sample (p:nat->term) n D i:=match i with 2=>n|3=>D|_=>p i end.
Definition raw b (e:nat->term) s (p:nat->term):=formulas [fact (e 1) (Succ (e 0)) Natural [p 0;p 2];fact (e 1) (Succ (e 0)) Natural [p 4;Succ (p 2)];
 fact (e 1) (Succ (e 0)) Natural [p 11;p 12];fact (e 1) (Succ (e 0)) Natural [p 13;p 14];child ArithmeticSourcePacketWindow.template e s (ArithmeticSourcePacketAccess.claim b (p 0) (p 1) (p 5) (p 6) (sort (p 11)))].
Lemma raw_rename b e s p f:rename_formula f (raw b e s p)=raw b (acted f e) (rename_term f s) (acted f p).
Proof. unfold raw;cbn [formulas rename_formula];rewrite !fact_rename,child_rename,ArithmeticSourcePacketAccess.claim_rename,ArithmeticSourceBinderDomain.sort_rename;reflexivity. Qed.
Lemma data_rename k b e s p f:rename_formula f (data k b e s p)=data k b (acted f e) (rename_term f s) (acted f p).
Proof. destruct k;[apply ArithmeticSourceBinderRows.pi_data_rename|apply ArithmeticSourceBinderRows.lam_data_rename]. Qed.
Lemma data_sample k b e s p n D:data k b e s (sample p n D)=data k b e s p. Proof. destruct k;reflexivity. Qed.
Lemma left_rename k p f:rename_term f (left k p)=left k (acted f p). Proof. destruct k;apply binary_rename. Qed.
Lemma right_rename k p f:rename_term f (right k p)=right k (acted f p). Proof. destruct k;apply binary_rename. Qed.
Lemma classifier_rename k p f:rename_term f (classifier k p)=classifier k (acted f p). Proof. destruct k;[apply ArithmeticSourceBinderDomain.sort_rename|apply binary_rename]. Qed.
Lemma goal_rename k b Q p f:rename_formula f (goal k b Q p)=goal k b (rename_parameters f Q) (acted f p).
Proof. unfold goal;rewrite ArithmeticSourcePacketAccess.value_rename,left_rename,right_rename,classifier_rename;reflexivity. Qed.
Local Ltac get H:=first [exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition basis G b e a s p (M:ArithmeticSourceTreeInduction.certificate G e) (H:derives G (raw b e s p)) (P:derives G (ArithmeticSourcePacketAccess.prefix e a (p 0) (p 1))):
 derives G (ArithmeticSourceBinderDomain.basis b e (prior a) s (sample p (a 14) (a 15))).
Proof.
 assert (N:derives G (fact (e 1) (Succ (e 0)) Natural [p 4;Succ (a 14)])).
 { eapply (ArithmeticFactTransport.transport _ _ _ Natural [p 4;Succ (p 2)]);[repeat split;[apply eq_reflexivity|apply successor;eapply ArithmeticNaturalFunctionality.natural_unique;[exact M|get H|eapply and_left;exact P]]|get H]. }
 unfold ArithmeticSourceBinderDomain.basis;repeat (apply and_intro;[first [exact M|exact N|get H|eapply and_left;exact P|eapply and_right;exact P]|]);apply eq_reflexivity.
Defined.
Definition run G k b0 e a b s p (L:derives G (ArithmeticSourceBinderLayout.grant e a b s)) (D:derives G (ArithmeticSourceBinderDomain.basis b0 e a s p)) (R:derives G (data k b0 e s p)):derives G (goal k b0 (at_model b) p).
Proof.
 apply (ArithmeticSourceBinderTrip.open_trip _ _ _ _ _ _ L);intros J f u v w m T;rewrite goal_rename,at_model_rename.
 pose proof (m _ D) as D1;rewrite ArithmeticSourceBinderDomain.basis_rename in D1;pose proof (m _ R) as R1;rewrite data_rename in R1.
 destruct k;[exact (ArithmeticSourceBinderRows.product _ _ _ _ _ _ _ _ _ _ T D1 R1)|exact (ArithmeticSourceBinderRows.abstraction _ _ _ _ _ _ _ _ _ _ T D1 R1)].
Defined.
Definition common G k b0 e c s p (M:ArithmeticSourceTreeInduction.certificate G e) (K:derives G (room e)) (Cap:derives G (Le (Add (Add s s) (numeral 4096)) c))
 (H:derives G (raw b0 e s p)) (R:derives G (data k b0 e s p)):
 derives G (ArithmeticSourcePacketWindow.covered e c (ArithmeticSourcePacketAccess.claim b0 (p 0) (p 1) (left k p) (right k p) (classifier k p))).
Proof.
 apply ArithmeticSourcePacketIntroduction.close;intros J f a m Bounds L Sg PX;rewrite left_rename,right_rename,classifier_rename.
 set (ev:=acted f e);set (pv:=acted f p);set (q:=sample pv (a 14) (a 15)).
 assert (BK:derives J (begins ev (prior a))) by (eapply (input_at _ _ _ _ Sg Bounds L)).
 assert (EN:derives J (ends ev (later a))) by (exact (output_at _ _ _ Sg Bounds)).
 pose proof (m _ M) as MM;rewrite model_rename in MM;pose proof (m _ H) as HH;rewrite raw_rename in HH.
 pose proof (m _ K) as KK;rewrite room_rename in KK;pose proof (m _ Cap) as CC;cbn [rename_formula rename_term] in CC;rewrite numeral_rename in CC.
 assert (Gr:derives J (ArithmeticSourceBinderLayout.grant ev (prior a) (later a) (rename_term f s))).
 { unfold ArithmeticSourceBinderLayout.grant;apply and_intro;[eapply and_left;exact Sg|apply and_intro;[exact KK|apply and_intro;[exact BK|apply and_intro;[exact EN|
 apply and_intro;[eapply (ArithmeticSourceBinderSchedule.fits J (a 0) (rename_term f s) (a 1) (rename_term f c));[exact CC|exact L]|apply eq_reflexivity]]]]]. }
 assert (BB:derives J (ArithmeticSourceBinderDomain.basis b0 ev (prior a) (rename_term f s) q)) by (exact (basis J b0 ev a (rename_term f s) pv MM HH PX)).
 pose proof (m _ R) as RR;rewrite data_rename in RR;assert (DD:derives J (data k b0 ev (rename_term f s) q)) by (unfold q;rewrite data_sample;exact RR).
 pose proof (run J k b0 ev (prior a) (later a) (rename_term f s) q Gr BB DD) as X;destruct k;exact X.
Defined.
End ArithmeticSourceBinderCover.
Print Assumptions ArithmeticSourceBinderCover.common.
