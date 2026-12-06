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
Module ArithmeticStandardBoundSyntax.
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
Definition inputs (f:nat->term):=And (model (f 0) (f 1) (Succ (f 0)))
 (And (ArithmeticNormalizedFacts.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2)))
 (And (ArithmeticHeadPathProgram.model (f 4) (f 3) (Succ (f 2)) (f 5))
 (And (ArithmeticStandardProgram.model (f 6) (f 5) (Succ (f 4)) (f 7))
 (And (fact (f 1) (Succ (f 0)) Scope [f 14;f 15])
 (And (ArithmeticStandardProgram.fact (f 6) (f 7) (f 14) (f 15) (f 16) (f 17))
 (And (model (f 8) (f 9) (Succ (f 8)))
 (And (ArithmeticNormalizedFacts.model (f 8) (f 9) (Succ (f 8)) (f 10) (Succ (f 8)))
 (And (ArithmeticHeadPathProgram.model (f 8) (f 10) (Succ (f 8)) (f 11))
 (And (ArithmeticStandardProgram.model (f 12) (f 11) (Succ (f 8)) (f 13))
 (And (Le (destination_bound (f 14) (f 15) (f 16)) (f 8))
 ((Le (standard_bound (f 14) (f 15) (f 16)) (f 12))))))))))))).
Definition output (f:nat->term):=And (ArithmeticPairEnvelope.envelope (exponent (f 14) (f 15) (f 16)) (f 17))
 (And (fact (f 9) (Succ (f 8)) Scope [f 14;f 17])
 (ArithmeticStandardProgram.fact (f 12) (f 13) (f 14) (f 15) (f 16) (f 17))).
Definition original (f:nat->term) U:=model (original_bound (f 0) (f 14) (f 15) (f 16)) U (Succ (original_bound (f 0) (f 14) (f 15) (f 16))).
Definition normal (f:nat->term) U Z:=ArithmeticNormalizedFacts.model (f 2) U (Succ (original_bound (f 0) (f 14) (f 15) (f 16))) Z (Succ (f 2)).
Definition path (f:nat->term) Z H:=ArithmeticHeadPathProgram.model (f 4) Z (Succ (f 2)) H.
Definition standard (f:nat->term) H S:=ArithmeticStandardProgram.model (f 6) H (Succ (f 4)) S.
Definition steps (f:nat->term) Z Q:=ArithmeticNormalStepProgram.model (step_bound (f 4)) Z (Succ (f 2)) Q.
Definition counts (f:nat->term) D:=ArithmeticTermNodesProgram.model (count_bound (f 0) (f 4) (f 14) (f 15) (f 16)) D.
Definition parameters (f:nat->term) U Z H S Q D idx:=match idx with
 |0=>original_bound (f 0) (f 14) (f 15) (f 16)|1=>U|2=>f 2|3=>Z|4=>f 4|5=>H
 |6=>step_bound (f 4)|7=>Q|8=>count_bound (f 0) (f 4) (f 14) (f 15) (f 16)|9=>D|10=>f 6|11=>S
 |12=>context0 (f 14) (f 15) (f 16)|13=>nodes (f 15) (f 16)|14=>f 15|15=>seed (f 15)|16=>f 16|17=>code_clock (f 15) (f 16)
 |18=>f 8|19=>f 9|20=>f 10|21=>f 11|22=>f 12|_=>f 13 end.
Lemma inputs_rename f  rho : rename_formula rho (inputs f )=inputs (fun z=>rename_term rho (f z)) .
Proof. unfold inputs;cbn [rename_formula rename_term];rewrite !model_rename,!ArithmeticNormalizedFacts.model_rename,!ArithmeticHeadPathProgram.model_rename,!ArithmeticStandardProgram.model_rename,fact_rename,ArithmeticStandardProgram.fact_rename,destination_bound_rename,standard_bound_rename;reflexivity. Qed.
Lemma output_rename f  rho : rename_formula rho (output f )=output (fun z=>rename_term rho (f z)) .
Proof. unfold output;cbn [rename_formula rename_term];rewrite ArithmeticCallEnvelope.envelope_rename,exponent_rename,fact_rename,ArithmeticStandardProgram.fact_rename;reflexivity. Qed.
Lemma original_rename f U rho : rename_formula rho (original f U)=original (fun z=>rename_term rho (f z)) (rename_term rho U).
Proof. unfold original;cbn [rename_formula rename_term];rewrite model_rename,!original_bound_rename;reflexivity. Qed.
Lemma normal_rename f U Z rho : rename_formula rho (normal f U Z)=normal (fun z=>rename_term rho (f z)) (rename_term rho U) (rename_term rho Z).
Proof. unfold normal;rewrite ArithmeticNormalizedFacts.model_rename;cbn [rename_term];rewrite original_bound_rename;reflexivity. Qed.
Lemma path_rename f Z H rho : rename_formula rho (path f Z H)=path (fun z=>rename_term rho (f z)) (rename_term rho Z) (rename_term rho H).
Proof. unfold path;cbn [rename_formula rename_term];rewrite ArithmeticHeadPathProgram.model_rename;reflexivity. Qed.
Lemma standard_rename f H S rho : rename_formula rho (standard f H S)=standard (fun z=>rename_term rho (f z)) (rename_term rho H) (rename_term rho S).
Proof. unfold standard;cbn [rename_formula rename_term];rewrite ArithmeticStandardProgram.model_rename;reflexivity. Qed.
Lemma steps_rename f Z Q rho : rename_formula rho (steps f Z Q)=steps (fun z=>rename_term rho (f z)) (rename_term rho Z) (rename_term rho Q).
Proof. unfold steps;cbn [rename_formula rename_term];rewrite ArithmeticNormalStepProgram.model_rename,step_bound_rename;reflexivity. Qed.
Lemma counts_rename f D rho : rename_formula rho (counts f D)=counts (fun z=>rename_term rho (f z)) (rename_term rho D).
Proof. unfold counts;cbn [rename_formula rename_term];rewrite ArithmeticTermNodesProgram.model_rename,count_bound_rename;reflexivity. Qed.
Definition source_original G f (HI:derives G (inputs f)) : derives G (model (f 0) (f 1) (Succ (f 0))).
Proof. eapply and_left;exact HI. Defined.
Definition source_normal G f (HI:derives G (inputs f)) : derives G (ArithmeticNormalizedFacts.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2))).
Proof. eapply and_left;do 1 eapply and_right;exact HI. Defined.
Definition source_head G f (HI:derives G (inputs f)) : derives G (ArithmeticHeadPathProgram.model (f 4) (f 3) (Succ (f 2)) (f 5)).
Proof. eapply and_left;do 2 eapply and_right;exact HI. Defined.
Definition source_standard G f (HI:derives G (inputs f)) : derives G (ArithmeticStandardProgram.model (f 6) (f 5) (Succ (f 4)) (f 7)).
Proof. eapply and_left;do 3 eapply and_right;exact HI. Defined.
Definition source_scope G f (HI:derives G (inputs f)) : derives G (fact (f 1) (Succ (f 0)) Scope [f 14;f 15]).
Proof. eapply and_left;do 4 eapply and_right;exact HI. Defined.
Definition source_fact G f (HI:derives G (inputs f)) : derives G (ArithmeticStandardProgram.fact (f 6) (f 7) (f 14) (f 15) (f 16) (f 17)).
Proof. eapply and_left;do 5 eapply and_right;exact HI. Defined.
Definition destination_original G f (HI:derives G (inputs f)) : derives G (model (f 8) (f 9) (Succ (f 8))).
Proof. eapply and_left;do 6 eapply and_right;exact HI. Defined.
Definition destination_normal G f (HI:derives G (inputs f)) : derives G (ArithmeticNormalizedFacts.model (f 8) (f 9) (Succ (f 8)) (f 10) (Succ (f 8))).
Proof. eapply and_left;do 7 eapply and_right;exact HI. Defined.
Definition destination_head G f (HI:derives G (inputs f)) : derives G (ArithmeticHeadPathProgram.model (f 8) (f 10) (Succ (f 8)) (f 11)).
Proof. eapply and_left;do 8 eapply and_right;exact HI. Defined.
Definition destination_standard G f (HI:derives G (inputs f)) : derives G (ArithmeticStandardProgram.model (f 12) (f 11) (Succ (f 8)) (f 13)).
Proof. eapply and_left;do 9 eapply and_right;exact HI. Defined.
Definition destination_capacity G f (HI:derives G (inputs f)) : derives G (Le (destination_bound (f 14) (f 15) (f 16)) (f 8)).
Proof. eapply and_left;do 10 eapply and_right;exact HI. Defined.
Definition standard_capacity G f (HI:derives G (inputs f)) : derives G (Le (standard_bound (f 14) (f 15) (f 16)) (f 12)).
Proof. do 11 eapply and_right;exact HI. Defined.
End ArithmeticStandardBoundSyntax.
Print Assumptions ArithmeticStandardBoundSyntax.standard_capacity.
