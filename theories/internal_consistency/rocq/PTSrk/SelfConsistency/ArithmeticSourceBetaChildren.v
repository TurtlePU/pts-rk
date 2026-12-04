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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBetaDispatch ArithmeticTypedSourceApplicationWindow ArithmeticTypedSourceBetaReserve ArithmeticSourceConversion.
Module ArithmeticSourceBetaChildren.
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

(** Slots 17--19 supply the argument, substituted codomain and contracted term. *)
Definition params (p:nat->term) i:=nth i [p 2;p 3;p 5;p 7;p 9;p 17;p 11;p 12;p 13;p 14;p 18;p 19] Zero.
Definition raw (e:nat->term) d (p:nat->term):=formulas [ArithmeticSourceBinderBody.codomain false e d p;ArithmeticSourceBinderBody.subject false e d p;
 child ArithmeticSourcePacketWindow.template e d (tj (p 0) (p 1) (p 17) (p 5));fact (e 1) (Succ (e 0)) Substitute [Zero;p 17;p 7;p 18];
 fact (e 1) (Succ (e 0)) Substitute [Zero;p 17;p 9;p 19]].
Definition answer Q p:=ArithmeticTypedSourceBetaDispatch.answer Q (params p).
Definition inputs P (p wa:nat->term):=formulas [ArithmeticTypedSourceBetaDispatch.domain P (params p) wa;nat_value P (p 11) (p 12);nat_value P (p 13) (p 14);
 ArithmeticTypedSourceImages.packet P (Succ (p 2)) (ext (p 3) (wa 7)) (p 7) (sort (p 13));ArithmeticTypedSourceImages.packet P (Succ (p 2)) (ext (p 3) (wa 7)) (p 9) (p 7);
 ArithmeticTypedSourceImages.packet P (p 2) (p 3) (p 17) (p 5)].
Lemma raw_rename e d p f:rename_formula f (raw e d p)=raw (acted f e) (rename_term f d) (acted f p).
Proof. unfold raw;cbn [formulas rename_formula];rewrite ArithmeticSourceBinderBody.codomain_rename,ArithmeticSourceBinderBody.subject_rename,child_rename,ArithmeticTypedSourceTreeViews.tj_rename,!fact_rename;reflexivity. Qed.
Lemma answer_rename Q p f:rename_formula f (answer Q p)=answer (rename_parameters f Q) (acted f p).
Proof. unfold answer;rewrite ArithmeticTypedSourceBetaDispatch.answer_rename;reflexivity. Qed.
Lemma inputs_rename P p wa f:rename_formula f (inputs P p wa)=inputs (rename_parameters f P) (acted f p) (acted f wa).
Proof. unfold inputs,ArithmeticTypedSourceBetaDispatch.domain,ArithmeticSourceEqualityPackets.left_point,nat_value;cbn [formulas rename_formula];rewrite ArithmeticTypedSourceImages.point_rename,!fact_rename,!ArithmeticTypedSourceImages.packet_rename,!ArithmeticSourceBinderDomain.ext_rename,!ArithmeticSourceBinderDomain.sort_rename;reflexivity. Qed.
Local Ltac get H:=first [exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Section Beta.
Context {G e a b s u v w p} (T:ArithmeticSourceBinderTrip.trip G e a b s u v w) (D:derives G (ArithmeticSourceBinderDomain.basis false e a s p)) (R:derives G (raw e s p)).
Definition argument:derives G (ArithmeticTypedSourceImages.packet (at_model w) (p 2) (p 3) (p 17) (p 5)).
Proof. eapply ArithmeticTypedSourceImageContext.packet_up;[exact (ArithmeticSourceBinderPass.in_body T)|eapply (ArithmeticSourceStageUse.premise G false e a u (p 0) (p 1) (p 17) (p 17));[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ R)))|exact (ArithmeticSourceBinderTrip.segment T)|
 exact (ArithmeticSourceBinderTrip.first T)|eapply and_left;exact (ArithmeticSourceBinderTrip.domain_paid T)|rewrite (ArithmeticSourceBinderTrip.domain_at T);apply ArithmeticOrderDeductions.reflexive|get D|get D]]. Defined.
Definition pack wa (Y:derives G (ArithmeticSourceEqualityPackets.equality_point (at_model u) (p 2) (p 3) (p 5) (p 5) (sort (p 11)) wa)):derives G (inputs (at_model w) p wa).
Proof.
 assert (A:derives G (nat_value (at_model u) (p 11) (p 12))) by (eapply (ArithmeticSourceStageUse.original G e u);[get D|exact (ArithmeticSourceBinderTrip.domain_paid T)|get D]).
 assert (M:derives G (conditions (at_model u))) by (eapply (conditions_at G e);do 2 eapply and_left;exact (ArithmeticSourceBinderTrip.domain_paid T)).
 pose proof (ArithmeticSourceConversion.sorted_classifier _ _ _ _ _ _ _ _ _ M A Y) as Pair.
 assert (X:derives G (ArithmeticSourceBinderDomain.extended e v p (wa 7))) by (eapply (ArithmeticSourceBinderPass.extended T);[get D|get D|exact Pair]).
 unfold inputs;apply and_intro;[eapply ArithmeticSourceBinderHead.point_up;[exact (ArithmeticSourceBinderPass.in_body T)|eapply and_left;exact Y]|].
 apply and_intro;[eapply (ArithmeticSourceStageUse.original G e w);[get D|exact (ArithmeticSourceBinderTrip.body_paid T)|get D]|apply and_intro;[eapply (ArithmeticSourceStageUse.original G e w);[get D|exact (ArithmeticSourceBinderTrip.body_paid T)|get D]|]].
 apply and_intro;[eapply ArithmeticSourceCommonImages.left_packet;eapply (ArithmeticSourceBinderPass.body T false (p 4) (ext (p 1) (p 5)) (Succ (p 2)) (ext (p 3) (wa 7)) (p 7) (p 8) (sort (p 13)));[exact (and_left _ _ _ R)|get D|exact X]|].
 apply and_intro;[eapply ArithmeticSourceCommonImages.left_packet;eapply (ArithmeticSourceBinderPass.body T false (p 4) (ext (p 1) (p 5)) (Succ (p 2)) (ext (p 3) (wa 7)) (p 9) (p 10) (p 7));[exact (and_left _ _ _ (and_right _ _ _ R))|get D|exact X]|].
 apply and_intro;[exact argument|apply eq_reflexivity].
Defined.
End Beta.
Definition open_inputs G e a b s u v w p (T:ArithmeticSourceBinderTrip.trip G e a b s u v w) (D:derives G (ArithmeticSourceBinderDomain.basis false e a s p)) (R:derives G (raw e s p)) B (C:forall J f wa,ArithmeticSourceModelWitnesses.extends G J f->derives J (inputs (at_model (moved f w)) (acted f p) wa)->derives J (rename_formula f B)):derives G B.
Proof.
 assert (V:derives G (ArithmeticSourceEqualityPackets.equality (at_model u) (p 2) (p 3) (p 5) (p 5) (sort (p 11)))) by
 (eapply (ArithmeticSourceBinderPass.domain T false (p 0) (p 1) (p 2) (p 3) (p 5) (p 6) (p 11));[get D|get D|get D]).
 apply (ArithmeticSourceCommonImages.at_point _ _ _ _ _ _ _ _ V);intros J f wa m Y;rewrite at_model_rename,ArithmeticSourceBinderDomain.sort_rename in Y.
 pose proof (ArithmeticSourceBinderTrip.act _ _ _ _ _ _ _ _ _ _ m T) as T1;pose proof (m _ D) as D1;rewrite ArithmeticSourceBinderDomain.basis_rename in D1.
 pose proof (m _ R) as R1;rewrite raw_rename in R1;apply (C J f wa m);exact (pack T1 D1 R1 wa Y).
Defined.
End ArithmeticSourceBetaChildren.
Print Assumptions ArithmeticSourceBetaChildren.open_inputs.
