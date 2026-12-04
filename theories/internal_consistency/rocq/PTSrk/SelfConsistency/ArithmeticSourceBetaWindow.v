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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBetaDispatch ArithmeticTypedSourceApplicationWindow ArithmeticTypedSourceBetaReserve.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBetaChildren ArithmeticTypedSourceApplicationReserve ArithmeticTypedSourceSuppliedApplication.
Module ArithmeticSourceBetaWindow.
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

Definition provision G (e:nat->term) src dst p wa:=forall goal,
 (forall J f H P lim,ArithmeticSourceModelWitnesses.extends G J f->derives J (ArithmeticTypedSourceApplicationWindow.model_frame (rename_parameters f src) H P (rename_parameters f dst) (rename_term f (e 0)))->
 derives J (ArithmeticTypedSourceBetaDispatch.support H P (rename_parameters f dst) (ArithmeticSourceBetaChildren.params (acted f p)) (acted f wa) lim)->derives J (rename_formula f goal))->derives G goal.
Local Ltac get H:=first [exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition finish G (e:nat->term) src dst s p wa (M:ArithmeticSourceTreeInduction.certificate G e) (R:derives G (ArithmeticSourceBetaChildren.raw e s p)) (Y:derives G (ArithmeticSourceBetaChildren.inputs src p wa))
 (F:provision G e src dst p wa):derives G (ArithmeticSourceBetaChildren.answer dst p).
Proof.
 apply F;intros J f H P lim m Frame Fund;rewrite ArithmeticSourceBetaChildren.answer_rename.
 pose proof (m _ M) as M1;rewrite model_rename in M1;pose proof (m _ R) as R1;rewrite ArithmeticSourceBetaChildren.raw_rename in R1;
 pose proof (m _ Y) as Y1;rewrite ArithmeticSourceBetaChildren.inputs_rename in Y1.
 pose proof (and_left _ _ _ Frame) as MH;apply and_right in Frame;pose proof (and_left _ _ _ Frame) as EX;apply and_right in Frame;
 pose proof (and_left _ _ _ Frame) as CV;apply and_right in Frame;pose proof (and_left _ _ _ Frame) as IN;apply and_right in Frame.
 unfold ArithmeticSourceBetaChildren.answer;eapply (ArithmeticTypedSourceBetaDispatch.beta J H P _ (rename_term f (e 0)) (rename_term f (e 1)) _ (acted f wa) lim);[
 |eapply ArithmeticTypedSourceImageContext.packet_up;[exact CV|get Y1]|eapply ArithmeticTypedSourceImageContext.packet_up;[exact CV|get Y1]|eapply ArithmeticTypedSourceImageContext.packet_up;[exact CV|get Y1]|exact Fund].
 unfold ArithmeticTypedSourceBetaDispatch.start;apply and_intro.
 - unfold ArithmeticTypedSourceSuppliedApplication.common;apply and_intro;[exact MH|apply and_intro;[exact EX|apply and_intro;[exact IN|apply and_intro;[eapply and_left;exact Frame|
 apply and_intro;[exact M1|apply and_intro;[eapply and_right;exact Frame|get R1]]]]]].
 - apply and_intro;[get R1|apply and_intro;[eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural);[exact CV|get Y1]|apply and_intro;[eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural);[exact CV|get Y1]|
 eapply ArithmeticSourceBinderHead.point_up;[exact CV|get Y1]]]].
Defined.
Definition head (p:nat->term):=ej (p 0) (p 1) (binary TApp (lam (p 5) (p 9)) (p 17)) (p 19) (p 18).
Definition rule (p:nat->term):=pair_term (nc 11) (codes [p 0;p 1;p 5;p 7;p 9;p 17;p 11;p 13]).
Definition origin (e:nat->term) a b c r d p:=formulas [source e c (head p);Eq (rule p) r;Eq (pair_term (head p) (pair_term r d)) c;
 Le (Add (ArithmeticSourceBinderSchedule.finish (index a) d) (ArithmeticTypedSourceBetaReserve.remaining r d)) (index b)].
Lemma head_rename p f:rename_term f (head p)=head (acted f p).
Proof. unfold head,lam;rewrite ArithmeticTypedSourceApplicationRules.ej_rename,!binary_rename;reflexivity. Qed.
Lemma rule_rename p f:rename_term f (rule p)=rule (acted f p).
Proof. unfold rule;rewrite pair_rename,ArithmeticTypedSourceApplicationRules.codes_rename;reflexivity. Qed.
Lemma remaining_rename r d f:rename_term f (ArithmeticTypedSourceBetaReserve.remaining r d)=ArithmeticTypedSourceBetaReserve.remaining (rename_term f r) (rename_term f d).
Proof. unfold ArithmeticTypedSourceBetaReserve.remaining,ArithmeticTypedSourceApplicationReserve.cube;cbn [rename_term];rewrite numeral_rename;reflexivity. Qed.
Lemma origin_rename e a b c r d p f:rename_formula f (origin e a b c r d p)=origin (acted f e) (moved f a) (moved f b) (rename_term f c) (rename_term f r) (rename_term f d) (acted f p).
Proof. unfold origin,source;cbn [formulas rename_formula];rewrite fact_rename,rule_rename,!pair_rename,head_rename;cbn [map rename_term];
 rewrite ?head_rename,remaining_rename;unfold ArithmeticSourceBinderSchedule.finish,ArithmeticSourceBinderSchedule.body_end,ArithmeticSourceBinderSchedule.body_from,ArithmeticSourceBinderSchedule.extend_to,ArithmeticSourceBinderSchedule.extend_from,ArithmeticSourceBinderSchedule.domain_end;
 repeat first [rewrite ArithmeticTowerFixedIteration.advance_rename|progress cbn [rename_term]];reflexivity. Qed.
Definition accounting G i r d:derives G (Eq (Add (ArithmeticSourceBinderSchedule.finish i d) (ArithmeticTypedSourceBetaReserve.remaining r d))
 (Add i (Add d (Add (Add d (numeral 2745)) (ArithmeticTypedSourceBetaReserve.remaining r d))))).
Proof. eapply transitivity;[apply addition_left,ArithmeticSourceBinderSchedule.total|];eapply transitivity;[apply ArithmeticAdditionAssociativity.associative|];apply addition_right.
 eapply transitivity;[apply ArithmeticAdditionAssociativity.associative|];eapply transitivity;[apply ArithmeticAdditionAssociativity.associative|].
 apply addition_right,symmetry,ArithmeticAdditionAssociativity.associative. Defined.
Definition room_after G i j c r d (C:derives G (Le (Add d (Add (Add d (numeral 2745)) (ArithmeticTypedSourceBetaReserve.remaining r d))) c))
 (L:derives G (Le (Add i c) j)):derives G (Le (Add (ArithmeticSourceBinderSchedule.finish i d) (ArithmeticTypedSourceBetaReserve.remaining r d)) j).
Proof. eapply left_equality;[apply symmetry,accounting|];eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact C|exact L]. Defined.
Definition work:=forall G e a b c r d u v w p wa,ArithmeticSourceBinderTrip.trip G e a b d u v w->
 derives G (origin e a b c r d p)->derives G (ArithmeticSourceBinderDomain.basis false e a d p)->derives G (ArithmeticSourceBetaChildren.raw e d p)->
 derives G (ArithmeticSourceBetaChildren.inputs (at_model w) p wa)->provision G e (at_model w) (at_model b) p wa.
Definition run G e a b c r d u v w p (W:work) (Tr:ArithmeticSourceBinderTrip.trip G e a b d u v w) (O:derives G (origin e a b c r d p))
 (D:derives G (ArithmeticSourceBinderDomain.basis false e a d p)) (R:derives G (ArithmeticSourceBetaChildren.raw e d p)):derives G (ArithmeticSourceBetaChildren.answer (at_model b) p).
Proof.
 apply (ArithmeticSourceBetaChildren.open_inputs _ _ _ _ _ _ _ _ _ Tr D R);intros J f wa m Y;rewrite ArithmeticSourceBetaChildren.answer_rename,at_model_rename.
 pose proof (m _ D) as D1;rewrite ArithmeticSourceBinderDomain.basis_rename in D1;pose proof (m _ R) as R1;rewrite ArithmeticSourceBetaChildren.raw_rename in R1.
 pose proof (m _ O) as O1;rewrite origin_rename in O1;pose proof (ArithmeticSourceBinderTrip.act _ _ _ _ _ _ _ _ _ _ m Tr) as T1.
 eapply (finish J (acted f e) (at_model (moved f w)) (at_model (moved f b)));[get D1|exact R1|exact Y|eapply W;[exact T1|exact O1|exact D1|exact R1|exact Y]].
Defined.
End ArithmeticSourceBetaWindow.
Print Assumptions ArithmeticSourceBetaWindow.finish.
Print Assumptions ArithmeticSourceBetaWindow.room_after.
Print Assumptions ArithmeticSourceBetaWindow.run.
