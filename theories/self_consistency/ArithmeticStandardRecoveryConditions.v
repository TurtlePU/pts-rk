(** One bounded target-code induction carries original Scope/code bounds and fixed-model Standard recovery. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardBranchReserve ArithmeticUniformNormalCodeStep ArithmeticQuadraticEnvelope ArithmeticTermNodesProgram ArithmeticStrongInduction ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoverySyntax ArithmeticNormalNodeEnvelope ArithmeticSubstitutionCodeSetup ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticHeadPathHistorySyntax ArithmeticStandardBounds ArithmeticTreeCodes.
Module ArithmeticStandardRecoveryConditions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds.
Import ArithmeticStandardRecoverySyntax.ArithmeticStandardRecoverySyntax.
Definition conditions (f:nat->term):=And (ArithmeticNormalNodeEnvelope.models (f 0) (f 1) (f 2) (f 3) (f 6) (f 7) (f 8) (f 9) (ArithmeticQuadraticEnvelope.value (f 14) (f 16)))
 (And (ArithmeticUniformNormalCodeStep.models (f 0) (f 1) (f 2) (f 3) (f 6) (f 7) (f 8) (f 9) (context f) (f 13) (ArithmeticUniformNormalCodeStep.value (context f) (f 13) (f 15) (f 17)))
 (And (ArithmeticHeadPathProgram.model (f 4) (f 3) (Succ (f 2)) (f 5))
 (And (ArithmeticStandardProgram.model (f 10) (f 5) (Succ (f 4)) (f 11))
 (And (Le (ArithmeticHeadPathHistorySyntax.limit (f 4)) (f 6))
 (And (Le (ArithmeticQuadraticEnvelope.value (f 14) (f 16)) (f 13))
 (And (Le (ArithmeticTreeCodes.numeral 5) (f 15))
 (And (model (f 18) (f 19) (Succ (f 18)))
 (And (ArithmeticNormalizedFacts.model (f 18) (f 19) (Succ (f 18)) (f 20) (Succ (f 18)))
 (And (ArithmeticHeadPathProgram.model (f 18) (f 20) (Succ (f 18)) (f 21))
 (And (ArithmeticStandardProgram.model (f 22) (f 21) (Succ (f 18)) (f 23))
 (And (Le (destination_bound f) (f 18))
 ((Le (ArithmeticStandardBounds.limit (raw f)) (f 22)))))))))))))).
Lemma conditions_rename f rho : rename_formula rho (conditions f)=conditions (fun z=>rename_term rho (f z)).
Proof. unfold conditions;cbn [rename_formula rename_term];rewrite ArithmeticNormalNodeEnvelope.models_rename,ArithmeticUniformNormalCodeStep.models_rename,ArithmeticQuadraticEnvelope.value_rename,ArithmeticUniformNormalCodeStep.value_rename,ArithmeticHeadPathProgram.model_rename,!ArithmeticStandardProgram.model_rename,ArithmeticHeadPathHistorySyntax.limit_rename,model_rename,ArithmeticNormalizedFacts.model_rename,ArithmeticHeadPathProgram.model_rename,destination_bound_rename,ArithmeticStandardBounds.limit_rename,raw_rename,context_rename;reflexivity. Qed.
Definition node_models G f (HC:derives G (conditions f)) : derives G (ArithmeticNormalNodeEnvelope.models (f 0) (f 1) (f 2) (f 3) (f 6) (f 7) (f 8) (f 9) (ArithmeticQuadraticEnvelope.value (f 14) (f 16))).
Proof. eapply and_left;exact HC. Defined.
Definition code_models G f (HC:derives G (conditions f)) : derives G (ArithmeticUniformNormalCodeStep.models (f 0) (f 1) (f 2) (f 3) (f 6) (f 7) (f 8) (f 9) (context f) (f 13) (ArithmeticUniformNormalCodeStep.value (context f) (f 13) (f 15) (f 17))).
Proof. eapply and_left;do 1 eapply and_right;exact HC. Defined.
Definition head_model G f (HC:derives G (conditions f)) : derives G (ArithmeticHeadPathProgram.model (f 4) (f 3) (Succ (f 2)) (f 5)).
Proof. eapply and_left;do 2 eapply and_right;exact HC. Defined.
Definition standard_model G f (HC:derives G (conditions f)) : derives G (ArithmeticStandardProgram.model (f 10) (f 5) (Succ (f 4)) (f 11)).
Proof. eapply and_left;do 3 eapply and_right;exact HC. Defined.
Definition history_capacity G f (HC:derives G (conditions f)) : derives G (Le (ArithmeticHeadPathHistorySyntax.limit (f 4)) (f 6)).
Proof. eapply and_left;do 4 eapply and_right;exact HC. Defined.
Definition node_ceiling G f (HC:derives G (conditions f)) : derives G (Le (ArithmeticQuadraticEnvelope.value (f 14) (f 16)) (f 13)).
Proof. eapply and_left;do 5 eapply and_right;exact HC. Defined.
Definition exponent_floor G f (HC:derives G (conditions f)) : derives G (Le (ArithmeticTreeCodes.numeral 5) (f 15)).
Proof. eapply and_left;do 6 eapply and_right;exact HC. Defined.
Definition destination_original G f (HC:derives G (conditions f)) : derives G (model (f 18) (f 19) (Succ (f 18))).
Proof. eapply and_left;do 7 eapply and_right;exact HC. Defined.
Definition destination_normalized G f (HC:derives G (conditions f)) : derives G (ArithmeticNormalizedFacts.model (f 18) (f 19) (Succ (f 18)) (f 20) (Succ (f 18))).
Proof. eapply and_left;do 8 eapply and_right;exact HC. Defined.
Definition destination_head G f (HC:derives G (conditions f)) : derives G (ArithmeticHeadPathProgram.model (f 18) (f 20) (Succ (f 18)) (f 21)).
Proof. eapply and_left;do 9 eapply and_right;exact HC. Defined.
Definition destination_standard G f (HC:derives G (conditions f)) : derives G (ArithmeticStandardProgram.model (f 22) (f 21) (Succ (f 18)) (f 23)).
Proof. eapply and_left;do 10 eapply and_right;exact HC. Defined.
Definition destination_capacity G f (HC:derives G (conditions f)) : derives G (Le (destination_bound f) (f 18)).
Proof. eapply and_left;do 11 eapply and_right;exact HC. Defined.
Definition standard_capacity G f (HC:derives G (conditions f)) : derives G (Le (ArithmeticStandardBounds.limit (raw f)) (f 22)).
Proof. do 12 eapply and_right;exact HC. Defined.
Definition original_model G f (HC:derives G (conditions f)) : derives G (model (f 0) (f 1) (Succ (f 0))).
Proof. eapply and_left;exact (node_models G f HC). Defined.
Definition normalized_model G f (HC:derives G (conditions f)) : derives G (ArithmeticNormalizedFacts.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2))).
Proof. eapply and_left;eapply and_right;exact (node_models G f HC). Defined.
Definition count_model G f (HC:derives G (conditions f)) : derives G (ArithmeticTermNodesProgram.model (f 8) (f 9)).
Proof. eapply and_left;do 3 eapply and_right;exact (node_models G f HC). Defined.
Definition scope_capacity G f (HC:derives G (conditions f)) : derives G
 (Le (ArithmeticSubstitutionCodeSetup.scope_head (context f) (ArithmeticUniformNormalCodeStep.value (context f) (f 13) (f 15) (f 17))) (f 0)).
Proof. eapply ArithmeticSubstitutionCodeSetup.scope_capacity;eapply and_left;exact (code_models G f HC). Defined.
End ArithmeticStandardRecoveryConditions.
Print Assumptions ArithmeticStandardRecoveryConditions.scope_capacity.
