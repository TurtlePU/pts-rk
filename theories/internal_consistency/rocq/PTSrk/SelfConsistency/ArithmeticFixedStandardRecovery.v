(** Fixed-height elementary bounds on actual counted head paths. All carriers
+    are auxiliary; the data bound uses only context, source and count. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallBounds ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming
 ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax
 ArithmeticNormalStepProgram ArithmeticNormalNodeEnvelope ArithmeticQuadraticEnvelope
 ArithmeticBoundedTermNodes ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryNodeSyntax
 ArithmeticNormalHistoryTraversal ArithmeticNormalHistoryRows.
From PTSrk.SelfConsistency Require Import ArithmeticUniformNormalCodeStep ArithmeticNormalHistoryNodes ArithmeticPairEnvelope ArithmeticAffineIterationEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryCodes ArithmeticExponentLaws ArithmeticCallEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSetup ArithmeticScopeModelRecovery ArithmeticNumericEnvelopes ArithmeticWeakTargetNodesSyntax ArithmeticStructuralCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticTermNodesProgram ArithmeticNormalizedProgram ArithmeticUniformHistoryCeiling ArithmeticHeadPathHistory ArithmeticHeadPathHistorySyntax ArithmeticHeadPathProgram ArithmeticTermNodesTotality ArithmeticTermNodesSyntax ArithmeticTermNodesBounds ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity ArithmeticNormalizedFacts ArithmeticOriginalModelExistence.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticStandardRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticStandardDataBudget ArithmeticStandardRecoverySyntax ArithmeticStandardRecoveryConditions ArithmeticStandardRecoveryBudget.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBoundSyntax ArithmeticNumeralDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBoundModels.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBoundInitialization ArithmeticNormalizedModelExistence.
Module ArithmeticFixedStandardRecovery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
 ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax ArithmeticNormalNodeEnvelope.ArithmeticNormalNodeEnvelope.
Import ArithmeticNormalHistoryNodeSyntax.ArithmeticNormalHistoryNodeSyntax.
Import ArithmeticUniformNormalCodeStep.ArithmeticUniformNormalCodeStep.
Import ArithmeticNormalHistoryCodeSyntax.ArithmeticNormalHistoryCodeSyntax.
Import ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticStandardDataBudget.ArithmeticStandardDataBudget.
Import ArithmeticStandardBoundSyntax.ArithmeticStandardBoundSyntax.
Import ArithmeticStandardBoundModels.ArithmeticStandardBoundModels.
Definition after_steps G f U Z H S Q (HI:derives G (inputs f))
 (MU:derives G (original f U))
 (MZ:derives G (normal f U Z))
 (MH:derives G (path f Z H))
 (MS:derives G (standard f H S))
 (MQ:derives G (steps f Z Q))
 : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite original_rename in PMU.
 pose proof (renaming _ _ Datatypes.S MZ) as PMZ;rewrite normal_rename in PMZ.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite path_rename in PMH.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite standard_rename in PMS.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite steps_rename in PMQ.
 pose proof (ArithmeticTermNodesProgram.exists_model G (count_bound (f 0) (f 4) (f 14) (f 15) (f 16))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite ?count_bound_rename,?step_bound_rename,?original_bound_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite output_rename.
 eapply (ArithmeticStandardBoundInitialization.with_models _ (fun z=>shift_term (f z)) (shift_term U) (shift_term Z) (shift_term H) (shift_term S) (shift_term Q) (Var 0));
 [relax PI|relax PMU|relax PMZ|relax PMH|relax PMS|relax PMQ|eapply and_right;apply here].
Defined.
Definition after_standard G f U Z H S (HI:derives G (inputs f))
 (MU:derives G (original f U))
 (MZ:derives G (normal f U Z))
 (MH:derives G (path f Z H))
 (MS:derives G (standard f H S))
 : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite original_rename in PMU.
 pose proof (renaming _ _ Datatypes.S MZ) as PMZ;rewrite normal_rename in PMZ.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite path_rename in PMH.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite standard_rename in PMS.
 pose proof (ArithmeticNormalStepProgram.exists_model G (step_bound (f 4)) Z (Succ (f 2))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite ?count_bound_rename,?step_bound_rename,?original_bound_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite output_rename.
 eapply (after_steps _ (fun z=>shift_term (f z)) (shift_term U) (shift_term Z) (shift_term H) (shift_term S) (Var 0));
 [relax PI|relax PMU|relax PMZ|relax PMH|relax PMS|eapply and_right;apply here].
Defined.
Definition after_path G f U Z H (HI:derives G (inputs f))
 (MU:derives G (original f U))
 (MZ:derives G (normal f U Z))
 (MH:derives G (path f Z H))
 : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite original_rename in PMU.
 pose proof (renaming _ _ Datatypes.S MZ) as PMZ;rewrite normal_rename in PMZ.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite path_rename in PMH.
 pose proof (ArithmeticStandardProgram.exists_model G (f 6) H (Succ (f 4))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite ?count_bound_rename,?step_bound_rename,?original_bound_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite output_rename.
 eapply (after_standard _ (fun z=>shift_term (f z)) (shift_term U) (shift_term Z) (shift_term H) (Var 0));
 [relax PI|relax PMU|relax PMZ|relax PMH|eapply and_right;apply here].
Defined.
Definition after_normal G f U Z (HI:derives G (inputs f))
 (MU:derives G (original f U))
 (MZ:derives G (normal f U Z))
 : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite original_rename in PMU.
 pose proof (renaming _ _ Datatypes.S MZ) as PMZ;rewrite normal_rename in PMZ.
 pose proof (ArithmeticHeadPathProgram.exists_model G (f 4) Z (Succ (f 2))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite ?count_bound_rename,?step_bound_rename,?original_bound_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite output_rename.
 eapply (after_path _ (fun z=>shift_term (f z)) (shift_term U) (shift_term Z) (Var 0));
 [relax PI|relax PMU|relax PMZ|eapply and_right;apply here].
Defined.
Definition after_original G f U (HI:derives G (inputs f))
 (MU:derives G (original f U))
 : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite original_rename in PMU.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G (f 2) U (Succ (original_bound (f 0) (f 14) (f 15) (f 16))) (Succ (f 2))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite ?count_bound_rename,?step_bound_rename,?original_bound_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite output_rename.
 eapply (after_normal _ (fun z=>shift_term (f z)) (shift_term U) (Var 0));
 [relax PI|relax PMU|eapply and_right;apply here].
Defined.
Definition construct G f  (HI:derives G (inputs f))
 : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (original_bound (f 0) (f 14) (f 15) (f 16)) (Succ (original_bound (f 0) (f 14) (f 15) (f 16)))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite ?count_bound_rename,?step_bound_rename,?original_bound_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite output_rename.
 eapply (after_original _ (fun z=>shift_term (f z))  (Var 0));
 [relax PI|eapply and_right;apply here].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 18
 (Imp (inputs (fun z=>Var (17-z))) (output (fun z=>Var (17-z)))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 18 apply all_intro;apply imp_intro,construct,here. Defined.
Definition fixed G B R N T P H V S C U Q D Y X n t j u
 (MR:derives G (model B R (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model P T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model V H (Succ P) S))
 (SC:derives G (fact R (Succ B) Scope [n;t]))
 (HF:derives G (ArithmeticStandardProgram.fact V S n t j u))
 (MU:derives G (model C U (Succ C)))
 (MQ:derives G (ArithmeticNormalizedFacts.model C U (Succ C) Q (Succ C)))
 (MD:derives G (ArithmeticHeadPathProgram.model C Q (Succ C) D))
 (MX:derives G (ArithmeticStandardProgram.model Y D (Succ C) X))
 (CC:derives G (Le (destination_bound n t j) C))
 (CY:derives G (Le (standard_bound n t j) Y)) :
 derives G (And (ArithmeticPairEnvelope.envelope (exponent n t j) u)
 (And (fact U (Succ C) Scope [n;u]) (ArithmeticStandardProgram.fact Y X n t j u))).
Proof.
 eapply (construct G (fun z=>match z with 0=>B|1=>R|2=>N|3=>T|4=>P|5=>H|6=>V|7=>S|8=>C|9=>U|10=>Q|11=>D|12=>Y|13=>X|14=>n|15=>t|16=>j|_=>u end)).
 apply and_intro;[exact MR|apply and_intro;[exact MN|apply and_intro;[exact MH|apply and_intro;[exact MS|apply and_intro;[exact SC|apply and_intro;[exact HF|apply and_intro;[exact MU|apply and_intro;[exact MQ|apply and_intro;[exact MD|apply and_intro;[exact MX|apply and_intro;[exact CC|exact CY]]]]]]]]]]].
Defined.
End ArithmeticFixedStandardRecovery.
Print Assumptions ArithmeticFixedStandardRecovery.closed.
Print Assumptions ArithmeticFixedStandardRecovery.fixed.
