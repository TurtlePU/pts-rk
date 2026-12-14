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
Module ArithmeticSourceBinderRules.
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
Definition product_fields i:=nth i [Var 0;Var 1;Var 2;Var 2;Var 3;Var 4;Var 4;Var 5;Var 5;Var 5;Var 5;Var 6;Var 8;Var 7;Var 9;Var 11;Var 10] Zero.
Theorem rule_product:ArithmeticSourceCutClosure.duty 4.
Proof.
 intros G e c cs H M E T C B V F;rewrite ArithmeticSourcePacketWindow.template_exact.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_product Natural [Var 0;Var 2] 0 ltac:(cbn;lia) eq_refl V) as F0.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_product Natural [Var 3;Succ (Var 2)] 6 ltac:(cbn;lia) eq_refl V) as F1.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_product Natural [Var 6;Var 8] 4 ltac:(cbn;lia) eq_refl V) as F2.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_product Natural [Var 7;Var 9] 5 ltac:(cbn;lia) eq_refl V) as F3.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_product Natural [Var 11;Var 10] 8 ltac:(cbn;lia) eq_refl V) as F4.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_product Maximum [Succ (Var 8);Var 9;Var 10] 7 ltac:(cbn;lia) eq_refl V) as F5.
 apply (ArithmeticSourceBinderCover.common G ArithmeticSourceBinderCover.Product false e c cs product_fields);[exact M|exact (ArithmeticSourceStageUse.ambient_room G e H)|
 eapply ArithmeticSourceBinderSchedule.capacity;[exact E|apply ArithmeticPairDeductions.tag_bound]| |].
 - unfold ArithmeticSourceBinderCover.raw;apply and_intro;[exact F0|apply and_intro;[exact F1|apply and_intro;[exact F2|apply and_intro;[exact F3|
 apply and_intro;[exact (and_left _ _ _ F)|apply eq_reflexivity]]]]].
 - apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ F))|apply and_intro;[exact F4|apply and_intro;[exact F5|apply eq_reflexivity]]].
Qed.
Definition lambda_fields i:=nth i [Var 0;Var 1;Var 2;Var 2;Var 3;Var 4;Var 4;Var 5;Var 5;Var 6;Var 6;Var 7;Var 9;Var 8;Var 10;Var 0;Var 0] Zero.
Theorem rule_lambda:ArithmeticSourceCutClosure.duty 5.
Proof.
 intros G e c cs H M E T C B V F;rewrite ArithmeticSourcePacketWindow.template_exact.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_lambda Natural [Var 0;Var 2] 0 ltac:(cbn;lia) eq_refl V) as F0.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_lambda Natural [Var 3;Succ (Var 2)] 7 ltac:(cbn;lia) eq_refl V) as F1.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_lambda Natural [Var 7;Var 9] 5 ltac:(cbn;lia) eq_refl V) as F2.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_lambda Natural [Var 8;Var 10] 6 ltac:(cbn;lia) eq_refl V) as F3.
 apply (ArithmeticSourceBinderCover.common G ArithmeticSourceBinderCover.Abstraction false e c cs lambda_fields);[exact M|exact (ArithmeticSourceStageUse.ambient_room G e H)|
 eapply ArithmeticSourceBinderSchedule.capacity;[exact E|apply ArithmeticPairDeductions.tag_bound]| |].
 - unfold ArithmeticSourceBinderCover.raw;apply and_intro;[exact F0|apply and_intro;[exact F1|apply and_intro;[exact F2|apply and_intro;[exact F3|
 apply and_intro;[exact (and_left _ _ _ F)|apply eq_reflexivity]]]]].
 - apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ F))|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ F)))].
Qed.
Definition product_equality_fields i:=nth i [Var 0;Var 1;Var 2;Var 2;Var 3;Var 4;Var 5;Var 6;Var 7;Var 6;Var 7;Var 8;Var 10;Var 9;Var 11;Var 13;Var 12] Zero.
Theorem rule_product_equality:ArithmeticSourceCutClosure.duty 12.
Proof.
 intros G e c cs H M E T C B V F;rewrite ArithmeticSourcePacketWindow.template_exact.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_product_equality Natural [Var 0;Var 2] 0 ltac:(cbn;lia) eq_refl V) as F0.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_product_equality Natural [Var 3;Succ (Var 2)] 8 ltac:(cbn;lia) eq_refl V) as F1.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_product_equality Natural [Var 8;Var 10] 6 ltac:(cbn;lia) eq_refl V) as F2.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_product_equality Natural [Var 9;Var 11] 7 ltac:(cbn;lia) eq_refl V) as F3.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_product_equality Natural [Var 13;Var 12] 10 ltac:(cbn;lia) eq_refl V) as F4.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_product_equality Maximum [Succ (Var 10);Var 11;Var 12] 9 ltac:(cbn;lia) eq_refl V) as F5.
 apply (ArithmeticSourceBinderCover.common G ArithmeticSourceBinderCover.Product true e c cs product_equality_fields);[exact M|exact (ArithmeticSourceStageUse.ambient_room G e H)|
 eapply ArithmeticSourceBinderSchedule.capacity;[exact E|apply ArithmeticPairDeductions.tag_bound]| |].
 - unfold ArithmeticSourceBinderCover.raw;apply and_intro;[exact F0|apply and_intro;[exact F1|apply and_intro;[exact F2|apply and_intro;[exact F3|
 apply and_intro;[exact (and_left _ _ _ F)|apply eq_reflexivity]]]]].
 - apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ F))|apply and_intro;[exact F4|apply and_intro;[exact F5|apply eq_reflexivity]]].
Qed.
Definition lambda_equality_fields i:=nth i [Var 0;Var 1;Var 2;Var 2;Var 3;Var 4;Var 5;Var 6;Var 6;Var 7;Var 8;Var 9;Var 11;Var 10;Var 12;Var 0;Var 0] Zero.
Theorem rule_lambda_equality:ArithmeticSourceCutClosure.duty 13.
Proof.
 intros G e c cs H M E T C B V F;rewrite ArithmeticSourcePacketWindow.template_exact.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_lambda_equality Natural [Var 0;Var 2] 0 ltac:(cbn;lia) eq_refl V) as F0.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_lambda_equality Natural [Var 3;Succ (Var 2)] 9 ltac:(cbn;lia) eq_refl V) as F1.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_lambda_equality Natural [Var 9;Var 11] 7 ltac:(cbn;lia) eq_refl V) as F2.
 pose proof (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_lambda_equality Natural [Var 10;Var 12] 8 ltac:(cbn;lia) eq_refl V) as F3.
 apply (ArithmeticSourceBinderCover.common G ArithmeticSourceBinderCover.Abstraction true e c cs lambda_equality_fields);[exact M|exact (ArithmeticSourceStageUse.ambient_room G e H)|
 eapply ArithmeticSourceBinderSchedule.capacity;[exact E|apply ArithmeticPairDeductions.tag_bound]| |].
 - unfold ArithmeticSourceBinderCover.raw;apply and_intro;[exact F0|apply and_intro;[exact F1|apply and_intro;[exact F2|apply and_intro;[exact F3|
 apply and_intro;[exact (and_left _ _ _ F)|apply eq_reflexivity]]]]].
 - apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ F)))|exact (and_left _ _ _ (and_right _ _ _ F))].
Qed.
Record worker_cases:=Workers {application:ArithmeticSourceCutClosure.duty 6;beta:ArithmeticSourceCutClosure.duty 11;application_equality:ArithmeticSourceCutClosure.duty 14}.
Definition remaining (C:worker_cases):ArithmeticSourceCutClosure.remaining:=ArithmeticSourceCutClosure.Remaining rule_product rule_lambda (application C) (beta C)
 rule_product_equality rule_lambda_equality (application_equality C).
Theorem consistency (C:worker_cases):derives [] ArithmeticCutCheckerTrace.consistency.
Proof. exact (ArithmeticSourceCutClosure.derive (remaining C)). Qed.
End ArithmeticSourceBinderRules.
Print Assumptions ArithmeticSourceBinderRules.rule_product.
Print Assumptions ArithmeticSourceBinderRules.rule_lambda.
Print Assumptions ArithmeticSourceBinderRules.rule_product_equality.
Print Assumptions ArithmeticSourceBinderRules.rule_lambda_equality.
Print Assumptions ArithmeticSourceBinderRules.consistency.
