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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceGradeCertificate ArithmeticTypedSourceGradeCases ArithmeticTypedSourceGradeRuleBasis ArithmeticTypedSourceGradeWindow ArithmeticTypedSourceGradeUse ArithmeticSourceBinderBudget ArithmeticSourceBinderEquality ArithmeticSourceBinderHead ArithmeticSourceBinderBody ArithmeticSourceBinderDomain ArithmeticSourceBinderTrip ArithmeticSourceBinderPass ArithmeticSourceBinderRows ArithmeticSourceBinderRules ArithmeticSourceBinderLayout ArithmeticSourceLocations ArithmeticTypedSourceImageContext ArithmeticTypedSourceGradeOrigins ArithmeticTypedSourceLiteralGrade.
Module ArithmeticTypedSourceGradedBinders.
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

Local Abbreviation grade:=ArithmeticTypedSourceGradeCertificate.grade.
Local Abbreviation covered:=ArithmeticTypedSourceGradeWindow.covered.
Local Abbreviation raw:=ArithmeticSourceBinderCover.raw.
Local Abbreviation sample:=ArithmeticSourceBinderCover.sample.
Local Abbreviation trip:=ArithmeticSourceBinderTrip.trip.
Local Abbreviation head_start:=ArithmeticSourceBinderBody.head_start.
Local Abbreviation head_end:=ArithmeticSourceBinderBody.head_end.
Import ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticSourceStageConstruction.ArithmeticSourceStageConstruction.
Definition bounds K (p:nat->term):=And (Le (Succ (p 12)) K) (Le (p 14) K).
Lemma bounds_rename K p f:rename_formula f (bounds K p)=bounds (rename_term f K) (acted f p). Proof. reflexivity. Qed.
Definition goal P (p:nat->term) K:=grade P (p 2) (p 3) (pi (p 5) (p 7)) K.
Lemma goal_rename P p K f:rename_formula f (goal P p K)=goal (rename_parameters f P) (acted f p) (rename_term f K).
Proof. unfold goal,pi;rewrite ArithmeticTypedSourceGradeCertificate.grade_rename,binary_rename;reflexivity. Qed.
Local Ltac choose_field H:=eapply ArithmeticTypedSourceLeafPackets.field;[exact H|solve [repeat first [apply ArithmeticTypedSourceLeafPackets.first|apply ArithmeticTypedSourceLeafPackets.later]]].
Local Ltac look:=match goal with H:derives _ (ArithmeticTypedSourceLeafPackets.fits _ _) |- _=>solve [choose_field H] end.
Local Ltac gather:=repeat (apply and_intro;[look|]);apply eq_reflexivity.
Local Ltac head_paid H L:=eapply transitive;[|exact L];choose_field H.
Local Ltac list_paid H L:=repeat (apply and_intro;[head_paid H L|]);apply eq_reflexivity.
Definition head G P Q start L n D A B U V da ia db ib a av b bv K
 (M:derives G (conditions Q)) (I:derives G (ArithmeticTypedSourceTransfer.includes P Q))
 (HA:derives G (ArithmeticTypedSourceImages.image P n D A (sort a) U da ia))
 (HB:derives G (ArithmeticTypedSourceImages.image P (Succ n) (ext D U) B (sort b) V db ib))
 (NA:derives G (nat_value P a av)) (NB:derives G (nat_value P b bv))
 (DA:derives G (Le (Succ av) K)) (DB:derives G (Le bv K))
 (B0:derives G (Le (syntax_bound P) start)) (N0:derives G (Le (normal_bound P) start))
 (S1:derives G (Le L (syntax_bound Q))) (N1:derives G (Le L (normal_bound Q))) (Cost:derives G (Le (ArithmeticTermTowerBounds.iterate 256 start) L)):
 derives G (grade Q n D (pi A B) K).
Proof.
 pose proof (ArithmeticSourceBinderHead.fields _ _ _ _ _ _ _ _ _ _ N0 HA) as AL;pose proof (ArithmeticSourceBinderHead.fields _ _ _ _ _ _ _ _ _ _ N0 HB) as BL.
 pose proof (ArithmeticSourceBinderHead.natural_fields _ _ _ _ _ B0 NA) as AG;pose proof (ArithmeticSourceBinderHead.natural_fields _ _ _ _ _ B0 NB) as BG.
 assert (Q0:derives G (ArithmeticTypedSourceLeafPackets.fits L (ArithmeticSourceBinderEquality.lam_queries n D A A B n n U V n da ia da db ib n n n a b av bv))).
 { eapply ArithmeticSourceBinderBudget.lam_paid;[gather|exact Cost]. }
 eapply ArithmeticTypedSourceGradeCases.product;[exact M|eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural);[exact I|exact NA]|eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural);[exact I|exact NB]|exact DA|exact DB|eapply ArithmeticTypedSourceImages.image_up;[exact I|exact HA]|eapply ArithmeticTypedSourceImages.image_up;[exact I|exact HB]|list_paid Q0 N1|head_paid Q0 S1|list_paid Q0 S1].
Defined.
Definition terminal G b0 e a b s u v w p U V da ia ea ja db ib eb jb K (T:trip G e a b s u v w)
 (A:derives G (ArithmeticSourceBinderDomain.domain_pair b0 (at_model w) p U da ia ea ja))
 (B:derives G (ArithmeticSourceBinderBody.codomain_pair false (at_model w) p U V db ib eb jb))
 (D:derives G (bounds K p)):derives G (goal (at_model b) p K).
Proof.
 pose proof (head_start _ _ _ (ArithmeticSourceBinderTrip.head_begin T)) as X;pose proof (head_end _ _ _ (ArithmeticSourceBinderTrip.last T)) as Y.
 unfold goal;eapply (head G (at_model w) (at_model b) (digit (raised 256 w)) (digit b));[
 eapply (conditions_at _ e);eapply and_left;exact (ArithmeticSourceBinderTrip.last T)|exact (ArithmeticSourceBinderPass.in_last T)|eapply and_left;eapply and_right;exact A|
 eapply and_left;eapply and_right;exact B|eapply and_left;exact A|eapply and_left;exact B|eapply and_left;exact D|eapply and_right;exact D|
 eapply and_left;exact X|eapply and_right;exact X|eapply and_left;exact Y|eapply and_right;exact Y|exact (ArithmeticSourceBinderTrip.queries T)].
Defined.
Definition inside G b0 e a b s u v w p U da ia ea ja K (T:trip G e a b s u v w) (B:derives G (ArithmeticSourceBinderDomain.basis b0 e a s p))
 (D:derives G (bounds K p)) (A:derives G (ArithmeticSourceBinderDomain.domain_pair b0 (at_model w) p U da ia ea ja))
 (X:derives G (ArithmeticSourceBinderDomain.extended e v p U)) (R:derives G (ArithmeticSourceBinderBody.codomain false e s p)):derives G (goal (at_model b) p K).
Proof.
 eapply (ArithmeticSourceBinderBody.open_codomain T B false U);[exact X|exact R|];intros J f V db ib eb jb m XX.
 rewrite goal_rename,at_model_rename. pose proof (m _ A) as AA;rewrite ArithmeticSourceBinderDomain.domain_pair_rename,at_model_rename in AA.
 pose proof (m _ D) as DD;rewrite bounds_rename in DD.
 eapply terminal;[exact (ArithmeticSourceBinderTrip.act _ _ _ _ _ _ _ _ _ _ m T)|exact AA|exact XX|exact DD].
Defined.
Definition run G b0 e a b s p K (L:derives G (ArithmeticSourceBinderLayout.grant e a b s)) (B:derives G (ArithmeticSourceBinderDomain.basis b0 e a s p))
 (D:derives G (bounds K p)) (R:derives G (ArithmeticSourceBinderBody.codomain false e s p)):derives G (goal (at_model b) p K).
Proof.
 apply (ArithmeticSourceBinderTrip.open_trip _ _ _ _ _ _ L);intros J f u v w m T;rewrite goal_rename,at_model_rename.
 pose proof (m _ B) as BB;rewrite ArithmeticSourceBinderDomain.basis_rename in BB. pose proof (m _ R) as RR;rewrite ArithmeticSourceBinderBody.codomain_rename in RR.
 pose proof (m _ D) as DD;rewrite bounds_rename in DD.
 eapply (ArithmeticSourceBinderDomain.open_domain _ _ _ _ _ _ _ _ _ _ _ T BB);intros J1 h U da ia ea ja mv AA XX.
 rewrite goal_rename,at_model_rename.
 pose proof (mv _ BB) as BBB;rewrite ArithmeticSourceBinderDomain.basis_rename in BBB. pose proof (mv _ RR) as RRR;rewrite ArithmeticSourceBinderBody.codomain_rename in RRR.
 pose proof (mv _ DD) as DDD;rewrite bounds_rename in DDD.
 eapply inside;[exact (ArithmeticSourceBinderTrip.act _ _ _ _ _ _ _ _ _ _ mv T)|exact BBB|exact DDD|exact AA|exact XX|exact RRR].
Defined.
Definition common G b0 e c s p (M:ArithmeticSourceTreeInduction.certificate G e) (K:derives G (room e)) (Cap:derives G (Le (Add (Add s s) (numeral 4096)) c))
 (H:derives G (ArithmeticSourceBinderCover.raw b0 e s p)) (R:derives G (ArithmeticSourceBinderBody.codomain false e s p)) (D:derives G (bounds c p)):
 derives G (covered e c (ArithmeticSourcePacketAccess.claim b0 (p 0) (p 1) (lam (p 5) (p 9)) (lam (p 6) (p 10)) (pi (p 5) (p 7)))).
Proof.
 apply ArithmeticTypedSourceGradeUse.close;intros J f win m FB L SG PX;unfold pi;rewrite binary_rename.
 set (ev:=acted f e);set (pv:=acted f p);set (q:=sample pv (win 14) (win 15)).
 pose proof (input_at _ _ _ _ SG FB L) as BK;pose proof (output_at _ _ _ SG FB) as EN.
 pose proof (m _ M) as MM;rewrite model_rename in MM;pose proof (m _ H) as HH;rewrite ArithmeticSourceBinderCover.raw_rename in HH.
 pose proof (m _ K) as KK;rewrite room_rename in KK;pose proof (m _ Cap) as CC;cbn [rename_formula rename_term] in CC;rewrite numeral_rename in CC.
 assert (Gr:derives J (ArithmeticSourceBinderLayout.grant ev (prior win) (later win) (rename_term f s))).
 { unfold ArithmeticSourceBinderLayout.grant;apply and_intro;[eapply and_left;exact SG|apply and_intro;[exact KK|apply and_intro;[exact BK|apply and_intro;[exact EN|
 apply and_intro;[eapply (ArithmeticSourceBinderSchedule.fits J (win 0) (rename_term f s) (win 1) (rename_term f c));[exact CC|exact L]|apply eq_reflexivity]]]]]. }
 pose proof (ArithmeticSourceBinderCover.basis J b0 ev win (rename_term f s) pv MM HH PX) as BB.
 pose proof (m _ R) as RR;rewrite ArithmeticSourceBinderBody.codomain_rename in RR. pose proof (m _ D) as DD;rewrite bounds_rename in DD.
 exact (run J b0 ev (prior win) (later win) (rename_term f s) q (rename_term f c) Gr BB DD RR).
Defined.
Definition rule_grade G W R j ys i v node cs c (M:derives G (model W R (Succ W))) (B:i<length ys)
 (N:derives G (fact R (Succ W) Natural [nth i ys Zero;v])) (E:derives G (Eq (pair_term node (pair_term (pair_term j (codes ys)) cs)) c)):
 derives G (Le (Succ v) c).
Proof. eapply transitive;[exact (ArithmeticTypedSourceGradeOrigins.written G W R j ys i v M B N)|eapply right_equality;[exact E|];eapply transitive;[apply forget_successor,ArithmeticPairDeductions.left_bound|apply forget_successor,ArithmeticPairDeductions.right_bound]]. Defined.
Definition lambda_case:ArithmeticTypedSourceGradeRuleBasis.duty 5.
Proof.
 intros G e c cs M R E J CH T V CAP OLD F H.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_lambda Natural [Var 0;Var 2] 0 ltac:(cbn;lia) eq_refl V) as F0.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_lambda Natural [Var 3;Succ (Var 2)] 7 ltac:(cbn;lia) eq_refl V) as F1.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_lambda Natural [Var 7;Var 9] 5 ltac:(cbn;lia) eq_refl V) as F2.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_lambda Natural [Var 8;Var 10] 6 ltac:(cbn;lia) eq_refl V) as F3.
 pose proof (ArithmeticTypedSourceGradeWindow.smaller _ e cs c (ArithmeticSourceTreeInduction.children_below _ _ _ _ _ E) CAP) as CC.
 eapply (common G false e c cs ArithmeticSourceBinderRules.lambda_fields);[exact M|exact R|eapply ArithmeticSourceBinderSchedule.capacity;[exact E|apply ArithmeticPairDeductions.tag_bound]| | |].
 - unfold ArithmeticSourceBinderCover.raw;apply and_intro;[exact F0|apply and_intro;[exact F1|apply and_intro;[exact F2|apply and_intro;[exact F3|apply and_intro;[eapply ArithmeticTypedSourceGradeUse.old_child;[exact CC|eapply and_left;exact F]|apply eq_reflexivity]]]]].
 - eapply ArithmeticTypedSourceGradeUse.old_child;[exact CC|eapply and_left;do 1 eapply and_right;exact F].
 - apply and_intro;[exact (rule_grade G _ _ (nc 5) [Var 0;Var 1;Var 4;Var 5;Var 6;Var 7;Var 8] 5 (Var 9) _ cs c M ltac:(cbn;lia) F2 E)|apply forget_successor;exact (rule_grade G _ _ (nc 5) [Var 0;Var 1;Var 4;Var 5;Var 6;Var 7;Var 8] 6 (Var 10) _ cs c M ltac:(cbn;lia) F3 E)].
Defined.
Definition lambda_equality_case:ArithmeticTypedSourceGradeRuleBasis.duty 13.
Proof.
 intros G e c cs M R E J CH T V CAP OLD F H.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_lambda_equality Natural [Var 0;Var 2] 0 ltac:(cbn;lia) eq_refl V) as F0.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_lambda_equality Natural [Var 3;Succ (Var 2)] 9 ltac:(cbn;lia) eq_refl V) as F1.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_lambda_equality Natural [Var 9;Var 11] 7 ltac:(cbn;lia) eq_refl V) as F2.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_lambda_equality Natural [Var 10;Var 12] 8 ltac:(cbn;lia) eq_refl V) as F3.
 pose proof (ArithmeticTypedSourceGradeWindow.smaller _ e cs c (ArithmeticSourceTreeInduction.children_below _ _ _ _ _ E) CAP) as CC.
 eapply (common G true e c cs ArithmeticSourceBinderRules.lambda_equality_fields);[exact M|exact R|eapply ArithmeticSourceBinderSchedule.capacity;[exact E|apply ArithmeticPairDeductions.tag_bound]| | |].
 - unfold ArithmeticSourceBinderCover.raw;apply and_intro;[exact F0|apply and_intro;[exact F1|apply and_intro;[exact F2|apply and_intro;[exact F3|apply and_intro;[eapply ArithmeticTypedSourceGradeUse.old_child;[exact CC|eapply and_left;exact F]|apply eq_reflexivity]]]]].
 - eapply ArithmeticTypedSourceGradeUse.old_child;[exact CC|eapply and_left;do 2 eapply and_right;exact F].
 - apply and_intro;[exact (rule_grade G _ _ (nc 13) [Var 0;Var 1;Var 4;Var 5;Var 6;Var 7;Var 8;Var 9;Var 10] 7 (Var 11) _ cs c M ltac:(cbn;lia) F2 E)|apply forget_successor;exact (rule_grade G _ _ (nc 13) [Var 0;Var 1;Var 4;Var 5;Var 6;Var 7;Var 8;Var 9;Var 10] 8 (Var 12) _ cs c M ltac:(cbn;lia) F3 E)].
Defined.
End ArithmeticTypedSourceGradedBinders.
Print Assumptions ArithmeticTypedSourceGradedBinders.lambda_case.
Print Assumptions ArithmeticTypedSourceGradedBinders.lambda_equality_case.
