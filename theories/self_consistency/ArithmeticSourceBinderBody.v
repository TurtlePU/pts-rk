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
Module ArithmeticSourceBinderBody.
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

Definition codomain b (e:nat->term) s (p:nat->term):=child ArithmeticSourcePacketWindow.template e s (ArithmeticSourcePacketAccess.claim b (p 4) (ext (p 1) (p 5)) (p 7) (p 8) (sort (p 13))).
Definition subject b (e:nat->term) s (p:nat->term):=child ArithmeticSourcePacketWindow.template e s (ArithmeticSourcePacketAccess.claim b (p 4) (ext (p 1) (p 5)) (p 9) (p 10) (p 7)).
Definition codomain_pair b P (p:nat->term) U V d i k j:=ArithmeticTypedSourceImages.pair P (Succ (p 2)) (ext (p 3) U) (p 7) (ArithmeticSourceCommonImages.rhs b (p 7) (p 8)) V d i k j (p 13) (p 14).
Definition body_point b P (p:nat->term) U w:=ArithmeticSourceEqualityPackets.equality_point P (Succ (p 2)) (ext (p 3) U) (p 9) (ArithmeticSourceCommonImages.rhs b (p 9) (p 10)) (p 7) w.
Lemma codomain_rename b e s p f:rename_formula f (codomain b e s p)=codomain b (acted f e) (rename_term f s) (acted f p).
Proof. unfold codomain;rewrite child_rename,ArithmeticSourcePacketAccess.claim_rename,ArithmeticSourceBinderDomain.ext_rename,ArithmeticSourceBinderDomain.sort_rename;reflexivity. Qed.
Lemma subject_rename b e s p f:rename_formula f (subject b e s p)=subject b (acted f e) (rename_term f s) (acted f p).
Proof. unfold subject;rewrite child_rename,ArithmeticSourcePacketAccess.claim_rename,ArithmeticSourceBinderDomain.ext_rename;reflexivity. Qed.
Lemma codomain_pair_rename b P p U V d i k j f:rename_formula f (codomain_pair b P p U V d i k j)=codomain_pair b (rename_parameters f P) (acted f p)
 (rename_term f U) (rename_term f V) (rename_term f d) (rename_term f i) (rename_term f k) (rename_term f j).
Proof. unfold codomain_pair;rewrite ArithmeticSourceBinderDomain.pair_rename,ArithmeticSourceBinderDomain.ext_rename,ArithmeticSourceBinderDomain.rhs_rename;reflexivity. Qed.
Local Ltac get H:=first [exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Section Body.
Context {G b0 e a b s u v w p} (T:ArithmeticSourceBinderTrip.trip G e a b s u v w) (D:derives G (ArithmeticSourceBinderDomain.basis b0 e a s p)).
Definition open_codomain b1 U B (X:derives G (ArithmeticSourceBinderDomain.extended e v p U)) (H:derives G (codomain b1 e s p))
 (C:forall J f V db ib eb jb,ArithmeticSourceModelWitnesses.extends G J f->
 derives J (codomain_pair b1 (at_model (moved f w)) (acted f p) (rename_term f U) V db ib eb jb)->derives J (rename_formula f B)):derives G B.
Proof.
 assert (I:derives G (ArithmeticSourceEqualityPackets.equality (at_model w) (Succ (p 2)) (ext (p 3) U) (p 7) (ArithmeticSourceCommonImages.rhs b1 (p 7) (p 8)) (sort (p 13)))) by
 (eapply (ArithmeticSourceBinderPass.body T);[exact H|get D|exact X]).
 eapply (ArithmeticSourceCommonImages.observe _ _ _ _ _ _ _ (p 14) _);[eapply (conditions_at G e);do 2 eapply and_left;exact (ArithmeticSourceBinderTrip.body_paid T)|
 eapply (ArithmeticSourceStageUse.original G e w);[get D|exact (ArithmeticSourceBinderTrip.body_paid T)|get D]|exact I|].
 intros J f V db ib eb jb m F;rewrite at_model_rename,ArithmeticSourceBinderDomain.ext_rename,ArithmeticSourceBinderDomain.rhs_rename in F.
 apply (C J f V db ib eb jb m);exact F.
Defined.
Definition open_body U B (X:derives G (ArithmeticSourceBinderDomain.extended e v p U)) (H:derives G (subject b0 e s p))
 (C:forall J f wp,ArithmeticSourceModelWitnesses.extends G J f->
 derives J (body_point b0 (at_model (moved f w)) (acted f p) (rename_term f U) wp)->derives J (rename_formula f B)):derives G B.
Proof.
 assert (I:derives G (ArithmeticSourceEqualityPackets.equality (at_model w) (Succ (p 2)) (ext (p 3) U) (p 9) (ArithmeticSourceCommonImages.rhs b0 (p 9) (p 10)) (p 7))) by
 (eapply (ArithmeticSourceBinderPass.body T);[exact H|get D|exact X]).
 apply (ArithmeticSourceCommonImages.at_point _ _ _ _ _ _ _ B I);intros J f wp m F;rewrite at_model_rename,ArithmeticSourceBinderDomain.ext_rename,ArithmeticSourceBinderDomain.rhs_rename in F;
 apply (C J f wp m);exact F.
Defined.
Definition wf_body:derives G (ArithmeticTypedSourceLeafPackets.wf (at_model w) (p 2) (p 3)).
Proof.
 assert (P:derives G (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (at_model a) (p 2) (p 1) (p 3))) by (get D).
 exact (and_left _ _ _ (ArithmeticTypedSourceImageContext.prefix_up _ _ _ _ _ _ _ _ (ArithmeticSourceBinderPass.in_body T) (ArithmeticSourceBinderPass.domain_prefix T _ _ _ P))).
Defined.
End Body.
Definition head_start G e w (H:derives G (begins e (raised 256 w))):
 derives G (And (Le (syntax_bound (at_model w)) (digit (raised 256 w))) (Le (normal_bound (at_model w)) (digit (raised 256 w)))).
Proof. apply and_intro;get (and_right _ _ _ H). Defined.
Definition head_end G e b (H:derives G (ends e b)):
 derives G (And (Le (digit b) (syntax_bound (at_model b))) (Le (digit b) (normal_bound (at_model b)))).
Proof. apply and_intro;[eapply transitive;[eapply and_right;exact H|apply ArithmeticTypedModelSyntax.syntax_cover]|eapply transitive;[eapply and_right;exact H|apply ArithmeticTypedModelSyntax.normal_cover]]. Defined.
End ArithmeticSourceBinderBody.
Print Assumptions ArithmeticSourceBinderBody.open_codomain.
Print Assumptions ArithmeticSourceBinderBody.open_body.
