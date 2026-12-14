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
From PTSrk.SelfConsistency Require Import ArithmeticSourceBinderCover ArithmeticSourceLeafRules ArithmeticSourceCutClosure ArithmeticCutCheckerTrace.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBinderRules ArithmeticSourceBetaChildren ArithmeticSourceBetaWindow ArithmeticTypedSourceBetaReserve ArithmeticTypedSourceApplicationReserve ArithmeticTypedSourceLiteralApplication ArithmeticTypedSourceApplicationWindow.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceGradeCertificate ArithmeticTypedSourceGradedBetaDispatch ArithmeticTypedSourceGradeWindow ArithmeticTypedSourceGradeUse ArithmeticTypedSourceGradeRuleBasis ArithmeticTypedSourceGradedBinders ArithmeticTypedSourceCanonicalUse ArithmeticSourceWorkerCases ArithmeticTermTowerBounds ArithmeticSourceWindowBudget.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBetaDispatch ArithmeticTypedSourceSuppliedApplication.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBetaGuard.
Module ArithmeticTypedSourceGradedBetaWindow.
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

Local Ltac get H:=first [exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Local Abbreviation provision:=ArithmeticSourceBetaWindow.provision.
Local Abbreviation origin:=ArithmeticSourceBetaWindow.origin.
Local Abbreviation origin_rename:=ArithmeticSourceBetaWindow.origin_rename.
Local Abbreviation work:=ArithmeticSourceBetaWindow.work.
Definition answer P (p:nat->term):=ArithmeticTypedSourceGradeCertificate.grade P (p 2) (p 3) (p 18) (p 14).
Lemma answer_rename P p f:rename_formula f (answer P p)=answer (rename_parameters f P) (acted f p).
Proof. apply ArithmeticTypedSourceGradeCertificate.grade_rename. Qed.
Definition finish G (e:nat->term) src dst s p wa (M:ArithmeticSourceTreeInduction.certificate G e) (R:derives G (ArithmeticSourceBetaChildren.raw e s p)) (Y:derives G (ArithmeticSourceBetaChildren.inputs src p wa))
 (F:provision G e src dst p wa):derives G (answer dst p).
Proof.
 apply F;intros J f H P lim m Frame Fund;rewrite answer_rename.
 pose proof (m _ M) as M1;rewrite model_rename in M1;pose proof (m _ R) as R1;rewrite ArithmeticSourceBetaChildren.raw_rename in R1;
 pose proof (m _ Y) as Y1;rewrite ArithmeticSourceBetaChildren.inputs_rename in Y1.
 pose proof (and_left _ _ _ Frame) as MH;apply and_right in Frame;pose proof (and_left _ _ _ Frame) as EX;apply and_right in Frame;
 pose proof (and_left _ _ _ Frame) as CV;apply and_right in Frame;pose proof (and_left _ _ _ Frame) as IN;apply and_right in Frame.
 unfold answer;eapply (ArithmeticTypedSourceGradedBetaDispatch.beta J H P _ (rename_term f (e 0)) (rename_term f (e 1)) (ArithmeticSourceBetaChildren.params (acted f p)) (acted f wa) lim);[
 |eapply ArithmeticTypedSourceImageContext.packet_up;[exact CV|get Y1]|eapply ArithmeticTypedSourceImageContext.packet_up;[exact CV|get Y1]|eapply ArithmeticTypedSourceImageContext.packet_up;[exact CV|get Y1]|exact Fund].
 unfold ArithmeticTypedSourceBetaDispatch.start;apply and_intro.
 - unfold ArithmeticTypedSourceSuppliedApplication.common;apply and_intro;[exact MH|apply and_intro;[exact EX|apply and_intro;[exact IN|apply and_intro;[eapply and_left;exact Frame|
 apply and_intro;[exact M1|apply and_intro;[eapply and_right;exact Frame|get R1]]]]]].
 - apply and_intro;[get R1|apply and_intro;[eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural);[exact CV|get Y1]|apply and_intro;[eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural);[exact CV|get Y1]|
 eapply ArithmeticSourceBinderHead.point_up;[exact CV|get Y1]]]].
Defined.
Definition run G e a b c r d u v w p (W:work) (Tr:ArithmeticSourceBinderTrip.trip G e a b d u v w) (O:derives G (origin e a b c r d p))
 (D:derives G (ArithmeticSourceBinderDomain.basis false e a d p)) (R:derives G (ArithmeticSourceBetaChildren.raw e d p)):derives G (answer (at_model b) p).
Proof.
 apply (ArithmeticSourceBetaChildren.open_inputs _ _ _ _ _ _ _ _ _ Tr D R);intros J f wa m Y;rewrite answer_rename,at_model_rename.
 pose proof (m _ D) as D1;rewrite ArithmeticSourceBinderDomain.basis_rename in D1;pose proof (m _ R) as R1;rewrite ArithmeticSourceBetaChildren.raw_rename in R1.
 pose proof (m _ O) as O1;rewrite origin_rename in O1;pose proof (ArithmeticSourceBinderTrip.act _ _ _ _ _ _ _ _ _ _ m Tr) as T1.
 eapply (finish J (acted f e) (at_model (moved f w)) (at_model (moved f b)));[get D1|exact R1|exact Y|eapply W;[exact T1|exact O1|exact D1|exact R1|exact Y]].
Defined.
Section WithWindow.
Variable rich:bool.
Variable use_window:ArithmeticSourceWorkerCases.at_window_guard rich answer.
Definition solve_guard G e a b c d p (L:derives G (ArithmeticSourceBinderLayout.grant e a b d)) (O:derives G (ArithmeticSourceBetaWindow.origin e a b c (ArithmeticSourceBetaWindow.rule p) d p))
 (D:derives G (ArithmeticSourceBinderDomain.basis false e a d p)) (R0:derives G (ArithmeticSourceBetaChildren.raw e d p)) (extra:derives G (ArithmeticSourceBetaGuard.guard rich e c p)):derives G (answer (at_model b) p).
Proof.
 apply (ArithmeticSourceBinderTrip.open_trip _ _ _ _ _ _ L);intros J f u v w m T;rewrite answer_rename,at_model_rename.
 pose proof (m _ O) as O1;rewrite ArithmeticSourceBetaWindow.origin_rename in O1;pose proof (m _ D) as D1;rewrite ArithmeticSourceBinderDomain.basis_rename in D1;pose proof (m _ R0) as R1;rewrite ArithmeticSourceBetaChildren.raw_rename in R1.
 pose proof (m _ extra) as ex;rewrite ArithmeticSourceBetaGuard.guard_ren in ex.
 exact (use_window _ _ _ _ _ _ _ _ _ _ _ T O1 D1 R1 ex).
Defined.
Definition common_guard G e c d p (BND:derives G (Le (p 14) c)) (M:ArithmeticSourceTreeInduction.certificate G e) (K:derives G (room e))
 (E:derives G (Eq (pair_term (ArithmeticSourceBetaWindow.head p) (pair_term (ArithmeticSourceBetaWindow.rule p) d)) c)) (T:derives G (source e c (ArithmeticSourceBetaWindow.head p)))
 (HB:derives G (Le (numeral 4096) (ArithmeticSourceBetaWindow.rule p))) (D:derives G (ArithmeticSourceBinderCover.raw false e d p)) (R0:derives G (ArithmeticSourceBetaChildren.raw e d p)) (extra:derives G (ArithmeticSourceBetaGuard.guard rich e c p)):derives G (ArithmeticTypedSourceGradeWindow.covered e c (ArithmeticSourceBetaWindow.head p)).
Proof.
 apply (ArithmeticTypedSourceGradeUse.close G true e c (p 0) (p 1) (binary TApp (lam (p 5) (p 9)) (p 17)) (p 19) (p 18));intros J f a m Bounds L Sg PX.

 set (ev:=acted f e);set (pv:=acted f p);set (q:=ArithmeticSourceBinderCover.sample pv (a 14) (a 15)).
 assert (BK:derives J (begins ev (prior a))) by (exact (input_at _ _ _ _ Sg Bounds L)).
 assert (EN:derives J (ends ev (later a))) by (exact (output_at _ _ _ Sg Bounds)).
 pose proof (m _ M) as MM;rewrite model_rename in MM;pose proof (m _ D) as DD;rewrite ArithmeticSourceBinderCover.raw_rename in DD;
 pose proof (m _ K) as KK;rewrite room_rename in KK.
 pose proof (m _ E) as EQ;cbn [rename_formula] in EQ;rewrite !pair_rename,ArithmeticSourceBetaWindow.head_rename,ArithmeticSourceBetaWindow.rule_rename in EQ.
 pose proof (m _ HB) as HH;cbn [rename_formula] in HH;rewrite numeral_rename,ArithmeticSourceBetaWindow.rule_rename in HH.
 pose proof (m _ T) as ST;unfold source in ST;rewrite fact_rename in ST;cbn [map] in ST;rewrite ArithmeticSourceBetaWindow.head_rename in ST.
 pose proof (m _ R0) as R1;rewrite ArithmeticSourceBetaChildren.raw_rename in R1.
 assert (Gr:derives J (ArithmeticSourceBinderLayout.grant ev (prior a) (later a) (rename_term f d))).
 { eapply ArithmeticSourceBinderLayout.slice;[eapply and_left;exact Sg|exact KK|exact BK|exact EN|exact EQ|eapply transitive;[|exact HH];apply ArithmeticNumeralDeductions.order;lia|exact L]. }
 assert (Org:derives J (ArithmeticSourceBetaWindow.origin ev (prior a) (later a) (rename_term f c) (ArithmeticSourceBetaWindow.rule q) (rename_term f d) q)).
 { unfold ArithmeticSourceBetaWindow.origin;apply and_intro;[exact ST|apply and_intro;[apply eq_reflexivity|apply and_intro;[exact EQ|apply and_intro;[|apply eq_reflexivity]]]].
   eapply (ArithmeticSourceBetaWindow.room_after J (a 0) (a 1) (rename_term f c));[eapply ArithmeticTypedSourceBetaReserve.parent;[exact EQ|exact HH]|exact L]. }
 assert (Basis:derives J (ArithmeticSourceBinderDomain.basis false ev (prior a) (rename_term f d) q)) by (exact (ArithmeticSourceBinderCover.basis J false ev a (rename_term f d) pv MM DD PX)).
 eapply ArithmeticTypedSourceGradeCertificate.transfer;[apply ArithmeticTypedSourceCanonicalUse.same;eapply ArithmeticSourceWindowBudget.last_model;exact Sg|exact (m _ BND)|].
 pose proof (m _ extra) as ex;rewrite ArithmeticSourceBetaGuard.guard_ren in ex.
 exact (solve_guard J ev (prior a) (later a) (rename_term f c) (rename_term f d) q Gr Org Basis R1 (ArithmeticSourceBetaGuard.sample J rich ev (rename_term f c) pv (a 14)(a 15) MM ex (and_left _ _ _ DD) (and_left _ _ _ PX))).
Defined.
Theorem rule_beta_guard :ArithmeticTypedSourceGradeRuleBasis.duty 11.
Proof.
 intros G e c d M RM E T C B V CAP OLD FX H.
 pose proof (ArithmeticSourceTreeInduction.children_below _ _ _ _ _ E) as LN.
 pose proof (ArithmeticSourceTreeInduction.restrict_before _ _ _ _ LN OLD) as HH.
 pose proof (ArithmeticSourcePremiseInduction.from_children (length (ArithmeticSourceTreeInduction.subgoals (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ArithmeticSourceTreeInduction.all_layouts)))))))))))))) G ArithmeticSourcePacketWindow.template e d d _ eq_refl M HH (reflexive _ _) C) as F.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_beta Context [Var 2;Var 1] 1 ltac:(cbn;lia) eq_refl V) as ctx.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_beta Natural [Var 0;Var 2] 0 ltac:(cbn;lia) eq_refl V) as N0.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_beta Natural [Var 3;Succ (Var 2)] 8 ltac:(cbn;lia) eq_refl V) as N1.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_beta Natural [Var 8;Var 10] 6 ltac:(cbn;lia) eq_refl V) as N2.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_beta Natural [Var 9;Var 11] 7 ltac:(cbn;lia) eq_refl V) as N3.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_beta Substitute [Zero;Var 7;Var 5;Var 12] 9 ltac:(cbn;lia) eq_refl V) as N4.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_beta Substitute [Zero;Var 7;Var 6;Var 13] 10 ltac:(cbn;lia) eq_refl V) as N5.
 assert (GB:derives G (Le (Var 11) c)) by (apply forget_successor;exact (ArithmeticTypedSourceGradedBinders.rule_grade G _ _ (nc 11) [Var 0;Var 1;Var 4;Var 5;Var 6;Var 7;Var 8;Var 9] 7 (Var 11) _ d c M ltac:(cbn;lia) N3 E)).
 apply (common_guard G e c d ArithmeticSourceWorkerCases.beta_fields GB M RM E T);[apply ArithmeticTypedSourceApplicationReserve.rule| | |].
 - unfold ArithmeticSourceBinderCover.raw;apply and_intro;[exact N0|apply and_intro;[exact N1|apply and_intro;[exact N2|apply and_intro;[exact N3|apply and_intro;[eapply and_left;exact F|apply eq_reflexivity]]]]].
 - unfold ArithmeticSourceBetaChildren.raw;apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ F))|apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ F)))|
 apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ F))))|apply and_intro;[exact N4|apply and_intro;[exact N5|apply eq_reflexivity]]]]].
 - apply ArithmeticSourceBetaGuard.introduce;[destruct rich;[exact CAP|apply eq_reflexivity]|exact ctx].
Qed.
End WithWindow.
Definition solve_with (W:ArithmeticSourceWorkerCases.at_window answer) G e a b c d p L O D R:=solve_guard false (ArithmeticSourceWorkerCases.forget_window _ W) G e a b c d p L O D R (eq_reflexivity _ _).
Definition common_with (W:ArithmeticSourceWorkerCases.at_window answer) G e c d p BN M K E T HB D R:=common_guard false (ArithmeticSourceWorkerCases.forget_window _ W) G e c d p BN M K E T HB D R (eq_reflexivity _ _).
Theorem rule_beta_with (W:ArithmeticSourceWorkerCases.at_window answer):ArithmeticTypedSourceGradeRuleBasis.duty 11.
Proof. exact (rule_beta_guard false (ArithmeticSourceWorkerCases.forget_window _ W)). Qed.

Definition legacy (Wk:ArithmeticSourceBetaWindow.work):ArithmeticSourceWorkerCases.at_window answer:=
 fun G e a b c r d u v w p=>run G e a b c r d u v w p Wk.
Definition solve G e a b c d p (Wk:ArithmeticSourceBetaWindow.work):=solve_with (legacy Wk) G e a b c d p.
Definition common G e c d p (Wk:ArithmeticSourceBetaWindow.work):=common_with (legacy Wk) G e c d p.
Theorem rule_beta (Wk:ArithmeticSourceBetaWindow.work):ArithmeticTypedSourceGradeRuleBasis.duty 11.
Proof. exact (rule_beta_with (legacy Wk)). Qed.
End ArithmeticTypedSourceGradedBetaWindow.
Print Assumptions ArithmeticTypedSourceGradedBetaWindow.rule_beta.
