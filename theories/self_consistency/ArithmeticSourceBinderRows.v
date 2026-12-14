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
Module ArithmeticSourceBinderRows.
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

Definition pi_data b (e:nat->term) s (p:nat->term):=formulas [ArithmeticSourceBinderBody.codomain b e s p;fact (e 1) (Succ (e 0)) Natural [p 15;p 16];
 fact (e 1) (Succ (e 0)) Maximum [Succ (p 12);p 14;p 16]].
Definition lam_data b e s p:=And (ArithmeticSourceBinderBody.codomain false e s p) (ArithmeticSourceBinderBody.subject b e s p).
Definition pi_result b Q (p:nat->term):=ArithmeticSourcePacketAccess.value b Q (p 2) (p 3) (pi (p 5) (p 7)) (pi (p 6) (p 8)) (sort (p 15)).
Definition lam_result b Q (p:nat->term):=ArithmeticSourcePacketAccess.value b Q (p 2) (p 3) (lam (p 5) (p 9)) (lam (p 6) (p 10)) (pi (p 5) (p 7)).
Lemma pi_data_rename b e s p f:rename_formula f (pi_data b e s p)=pi_data b (acted f e) (rename_term f s) (acted f p).
Proof. unfold pi_data;cbn [formulas rename_formula];rewrite ArithmeticSourceBinderBody.codomain_rename,!fact_rename;reflexivity. Qed.
Lemma lam_data_rename b e s p f:rename_formula f (lam_data b e s p)=lam_data b (acted f e) (rename_term f s) (acted f p).
Proof. unfold lam_data;cbn [rename_formula];rewrite ArithmeticSourceBinderBody.codomain_rename,ArithmeticSourceBinderBody.subject_rename;reflexivity. Qed.
Lemma pi_result_rename b Q p f:rename_formula f (pi_result b Q p)=pi_result b (rename_parameters f Q) (acted f p).
Proof. unfold pi_result,pi;rewrite ArithmeticSourcePacketAccess.value_rename,!binary_rename,ArithmeticSourceBinderDomain.sort_rename;reflexivity. Qed.
Lemma lam_result_rename b Q p f:rename_formula f (lam_result b Q p)=lam_result b (rename_parameters f Q) (acted f p).
Proof. unfold lam_result,lam,pi;rewrite ArithmeticSourcePacketAccess.value_rename,!binary_rename;reflexivity. Qed.
Definition pi_select G b Q p (H:derives G (ArithmeticSourceEqualityPackets.equality Q (p 2) (p 3) (pi (p 5) (p 7))
 (pi (ArithmeticSourceCommonImages.rhs b (p 5) (p 6)) (ArithmeticSourceCommonImages.rhs b (p 7) (p 8))) (sort (p 15)))):derives G (pi_result b Q p).
Proof. destruct b;[exact H|eapply ArithmeticSourceCommonImages.left_packet;exact H]. Defined.
Definition lam_select G b Q p (H:derives G (ArithmeticSourceEqualityPackets.equality Q (p 2) (p 3) (lam (p 5) (p 9))
 (lam (ArithmeticSourceCommonImages.rhs b (p 5) (p 6)) (ArithmeticSourceCommonImages.rhs b (p 9) (p 10))) (pi (p 5) (p 7)))):derives G (lam_result b Q p).
Proof. destruct b;[exact H|eapply ArithmeticSourceCommonImages.left_packet;exact H]. Defined.
Local Ltac get H:=first [exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Section Terminal.
Context {G b0 e a b s u v w p} (T:ArithmeticSourceBinderTrip.trip G e a b s u v w) (D:derives G (ArithmeticSourceBinderDomain.basis b0 e a s p)).
Definition pi_end U V da ia ea ja db ib eb jb (A:derives G (ArithmeticSourceBinderDomain.domain_pair b0 (at_model w) p U da ia ea ja))
 (B:derives G (ArithmeticSourceBinderBody.codomain_pair b0 (at_model w) p U V db ib eb jb)) (R:derives G (pi_data b0 e s p)):
 derives G (pi_result b0 (at_model b) p).
Proof.
 pose proof (ArithmeticSourceBinderBody.head_start _ _ _ (ArithmeticSourceBinderTrip.head_begin T)) as BS;pose proof (ArithmeticSourceBinderBody.head_end _ _ _ (ArithmeticSourceBinderTrip.last T)) as QS.
 apply pi_select;eapply (ArithmeticSourceBinderHead.product G (at_model w) (at_model b) (digit (raised 256 w)) (digit b));[
 eapply (conditions_at _ e);eapply and_left;exact (ArithmeticSourceBinderTrip.last T)|exact (ArithmeticSourceBinderPass.in_last T)|exact (ArithmeticSourceBinderBody.wf_body T D)|exact A|exact B|
 eapply (ArithmeticSourceStageUse.original G e w);[get D|exact (ArithmeticSourceBinderTrip.body_paid T)|get R]|
 eapply (ArithmeticSourceStageUse.original G e w);[get D|exact (ArithmeticSourceBinderTrip.body_paid T)|get R]|eapply and_left;exact BS|eapply and_right;exact BS|
 eapply and_left;exact QS|eapply and_right;exact QS|exact (ArithmeticSourceBinderTrip.queries T)].
Defined.
Definition lam_end U V da ia ea ja db ib eb jb wp (A:derives G (ArithmeticSourceBinderDomain.domain_pair b0 (at_model w) p U da ia ea ja))
 (B:derives G (ArithmeticSourceBinderBody.codomain_pair false (at_model w) p U V db ib eb jb)) (H:derives G (ArithmeticSourceBinderBody.body_point b0 (at_model w) p U wp)):
 derives G (lam_result b0 (at_model b) p).
Proof.
 pose proof (ArithmeticSourceBinderBody.head_start _ _ _ (ArithmeticSourceBinderTrip.head_begin T)) as BS;pose proof (ArithmeticSourceBinderBody.head_end _ _ _ (ArithmeticSourceBinderTrip.last T)) as QS.
 apply lam_select;eapply (ArithmeticSourceBinderHead.abstraction G (at_model w) (at_model b) (digit (raised 256 w)) (digit b));[
 eapply (conditions_at _ e);eapply and_left;exact (ArithmeticSourceBinderTrip.last T)|exact (ArithmeticSourceBinderPass.in_last T)|exact A|eapply and_left;eapply and_right;exact B|
 eapply and_left;exact B|exact H|eapply and_left;exact BS|eapply and_right;exact BS|eapply and_left;exact QS|
 eapply and_right;exact QS|exact (ArithmeticSourceBinderTrip.queries T)].
Defined.
End Terminal.
Local Ltac moveT T f m:=constr:(ArithmeticSourceBinderTrip.act _ _ _ _ _ _ _ _ _ _ m T).
Definition product_inside G b0 e a b s u v w p U da ia ea ja (T:ArithmeticSourceBinderTrip.trip G e a b s u v w) (D:derives G (ArithmeticSourceBinderDomain.basis b0 e a s p))
 (A:derives G (ArithmeticSourceBinderDomain.domain_pair b0 (at_model w) p U da ia ea ja)) (X:derives G (ArithmeticSourceBinderDomain.extended e v p U)) (R:derives G (pi_data b0 e s p)):
 derives G (pi_result b0 (at_model b) p).
Proof.
 eapply (ArithmeticSourceBinderBody.open_codomain T D b0 U);[exact X|get R|];intros J f V db ib eb jb m B.
 rewrite pi_result_rename,at_model_rename;pose proof (m _ D) as D1;rewrite ArithmeticSourceBinderDomain.basis_rename in D1.
 pose proof (m _ A) as A1;rewrite ArithmeticSourceBinderDomain.domain_pair_rename,at_model_rename in A1.
 pose proof (m _ R) as R1;rewrite pi_data_rename in R1.
 let T1:=moveT T f m in exact (pi_end T1 D1 _ _ _ _ _ _ _ _ _ _ A1 B R1).
Defined.
Definition product G b0 e a b s u v w p (T:ArithmeticSourceBinderTrip.trip G e a b s u v w) (D:derives G (ArithmeticSourceBinderDomain.basis b0 e a s p)) (R:derives G (pi_data b0 e s p)):
 derives G (pi_result b0 (at_model b) p).
Proof.
 apply (ArithmeticSourceBinderDomain.open_domain _ _ _ _ _ _ _ _ _ _ _ T D);intros J f U da ia ea ja m A X.
 rewrite pi_result_rename,at_model_rename;pose proof (m _ D) as D1;rewrite ArithmeticSourceBinderDomain.basis_rename in D1.
 pose proof (m _ R) as R1;rewrite pi_data_rename in R1.
 let T1:=moveT T f m in exact (product_inside _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T1 D1 A X R1).
Defined.
Definition lambda_body G b0 e a b s u v w p U V da ia ea ja db ib eb jb (T:ArithmeticSourceBinderTrip.trip G e a b s u v w) (D:derives G (ArithmeticSourceBinderDomain.basis b0 e a s p))
 (A:derives G (ArithmeticSourceBinderDomain.domain_pair b0 (at_model w) p U da ia ea ja)) (B:derives G (ArithmeticSourceBinderBody.codomain_pair false (at_model w) p U V db ib eb jb))
 (X:derives G (ArithmeticSourceBinderDomain.extended e v p U)) (R:derives G (ArithmeticSourceBinderBody.subject b0 e s p)):derives G (lam_result b0 (at_model b) p).
Proof.
 apply (ArithmeticSourceBinderBody.open_body T D U _ X R);intros J f wp m H;rewrite lam_result_rename,at_model_rename;pose proof (m _ A) as A1;rewrite ArithmeticSourceBinderDomain.domain_pair_rename,at_model_rename in A1.
 pose proof (m _ B) as B1;rewrite ArithmeticSourceBinderBody.codomain_pair_rename,at_model_rename in B1.
 let T1:=moveT T f m in exact (lam_end T1 _ _ _ _ _ _ _ _ _ _ _ A1 B1 H).
Defined.
Definition lambda_inside G b0 e a b s u v w p U da ia ea ja (T:ArithmeticSourceBinderTrip.trip G e a b s u v w) (D:derives G (ArithmeticSourceBinderDomain.basis b0 e a s p))
 (A:derives G (ArithmeticSourceBinderDomain.domain_pair b0 (at_model w) p U da ia ea ja)) (X:derives G (ArithmeticSourceBinderDomain.extended e v p U)) (R:derives G (lam_data b0 e s p)):
 derives G (lam_result b0 (at_model b) p).
Proof.
 eapply (ArithmeticSourceBinderBody.open_codomain T D false U);[exact X|eapply and_left;exact R|];intros J f V db ib eb jb m B.
 rewrite lam_result_rename,at_model_rename;pose proof (m _ D) as D1;rewrite ArithmeticSourceBinderDomain.basis_rename in D1.
 pose proof (m _ A) as A1;rewrite ArithmeticSourceBinderDomain.domain_pair_rename,at_model_rename in A1.
 pose proof (m _ X) as X1;rewrite ArithmeticSourceBinderDomain.extended_rename in X1.
 pose proof (m _ R) as R1;rewrite lam_data_rename in R1.
 let T1:=moveT T f m in eapply lambda_body;[exact T1|exact D1|exact A1|exact B|exact X1|eapply and_right;exact R1].
Defined.
Definition abstraction G b0 e a b s u v w p (T:ArithmeticSourceBinderTrip.trip G e a b s u v w) (D:derives G (ArithmeticSourceBinderDomain.basis b0 e a s p)) (R:derives G (lam_data b0 e s p)):
 derives G (lam_result b0 (at_model b) p).
Proof.
 apply (ArithmeticSourceBinderDomain.open_domain _ _ _ _ _ _ _ _ _ _ _ T D);intros J f U da ia ea ja m A X.
 rewrite lam_result_rename,at_model_rename;pose proof (m _ D) as D1;rewrite ArithmeticSourceBinderDomain.basis_rename in D1.
 pose proof (m _ R) as R1;rewrite lam_data_rename in R1.
 let T1:=moveT T f m in eapply lambda_inside;[exact T1|exact D1|exact A|exact X|exact R1].
Defined.
End ArithmeticSourceBinderRows.
Print Assumptions ArithmeticSourceBinderRows.product.
Print Assumptions ArithmeticSourceBinderRows.abstraction.
