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
Module ArithmeticUniformPathEnvelope.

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
Definition nodes t j:=ArithmeticQuadraticEnvelope.value t j.
Definition context n t j:=Add n (nodes t j).
Definition seed t:=Add t (numeral 16).
Definition exponent n t j:=value (context n t j) (nodes t j) (seed t) j.
Definition original_bound B n t j:=Add B
 (Add (ArithmeticNumericEnvelopes.head_limit (Add (context n t j) (nodes t j)))
 (ArithmeticScopeModelRecovery.capacity (ArithmeticSubstitutionCodeSetup.scope_head (context n t j) (exponent n t j)))).
Definition step_bound P:=ArithmeticHeadPathHistorySyntax.limit P.
Definition count_bound B P n t j:=Add (ArithmeticTermNodesBounds.limit (original_bound B n t j))
 (ArithmeticTermNodesProgram.query (Add (original_bound B n t j) (step_bound P)) (nodes t j)).
Lemma nodes_rename t j rho : rename_term rho (nodes t j)=
 nodes (rename_term rho t) (rename_term rho j).
Proof. unfold nodes;cbn [rename_term];rewrite ?ArithmeticQuadraticEnvelope.value_rename,?value_rename,?numeral_rename,?ArithmeticNumericEnvelopes.head_limit_rename,?ArithmeticScopeModelRecovery.capacity_rename,?ArithmeticSubstitutionCodeSetup.scope_head_rename,?ArithmeticHeadPathHistorySyntax.limit_rename,?ArithmeticTermNodesBounds.limit_rename,?ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma nodes_subst t j sigma : subst_term sigma (nodes t j)=
 nodes (subst_term sigma t) (subst_term sigma j).
Proof. unfold nodes;cbn [subst_term];rewrite ?ArithmeticQuadraticEnvelope.value_subst,?value_subst,?numeral_subst,?ArithmeticNumericEnvelopes.head_limit_subst,?ArithmeticScopeModelRecovery.capacity_subst,?ArithmeticSubstitutionCodeSetup.scope_head_subst,?ArithmeticTermNodesBounds.limit_subst,?ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma context_rename n t j rho : rename_term rho (context n t j)=
 context (rename_term rho n) (rename_term rho t) (rename_term rho j).
Proof. unfold context;cbn [rename_term];rewrite ?ArithmeticQuadraticEnvelope.value_rename,?value_rename,?numeral_rename,?ArithmeticNumericEnvelopes.head_limit_rename,?ArithmeticScopeModelRecovery.capacity_rename,?ArithmeticSubstitutionCodeSetup.scope_head_rename,?ArithmeticHeadPathHistorySyntax.limit_rename,?ArithmeticTermNodesBounds.limit_rename,?ArithmeticCallSyntax.invoke_rename,?nodes_rename;reflexivity. Qed.
Lemma context_subst n t j sigma : subst_term sigma (context n t j)=
 context (subst_term sigma n) (subst_term sigma t) (subst_term sigma j).
Proof. unfold context;cbn [subst_term];rewrite ?ArithmeticQuadraticEnvelope.value_subst,?value_subst,?numeral_subst,?ArithmeticNumericEnvelopes.head_limit_subst,?ArithmeticScopeModelRecovery.capacity_subst,?ArithmeticSubstitutionCodeSetup.scope_head_subst,?ArithmeticTermNodesBounds.limit_subst,?ArithmeticCallSyntax.invoke_subst,?nodes_subst;reflexivity. Qed.
Lemma seed_rename t rho : rename_term rho (seed t)=
 seed (rename_term rho t).
Proof. unfold seed;cbn [rename_term];rewrite ?ArithmeticQuadraticEnvelope.value_rename,?value_rename,?numeral_rename,?ArithmeticNumericEnvelopes.head_limit_rename,?ArithmeticScopeModelRecovery.capacity_rename,?ArithmeticSubstitutionCodeSetup.scope_head_rename,?ArithmeticHeadPathHistorySyntax.limit_rename,?ArithmeticTermNodesBounds.limit_rename,?ArithmeticCallSyntax.invoke_rename,?nodes_rename,?context_rename;reflexivity. Qed.
Lemma seed_subst t sigma : subst_term sigma (seed t)=
 seed (subst_term sigma t).
Proof. unfold seed;cbn [subst_term];rewrite ?ArithmeticQuadraticEnvelope.value_subst,?value_subst,?numeral_subst,?ArithmeticNumericEnvelopes.head_limit_subst,?ArithmeticScopeModelRecovery.capacity_subst,?ArithmeticSubstitutionCodeSetup.scope_head_subst,?ArithmeticTermNodesBounds.limit_subst,?ArithmeticCallSyntax.invoke_subst,?nodes_subst,?context_subst;reflexivity. Qed.
Lemma exponent_rename n t j rho : rename_term rho (exponent n t j)=
 exponent (rename_term rho n) (rename_term rho t) (rename_term rho j).
Proof. unfold exponent;cbn [rename_term];rewrite ?ArithmeticQuadraticEnvelope.value_rename,?value_rename,?numeral_rename,?ArithmeticNumericEnvelopes.head_limit_rename,?ArithmeticScopeModelRecovery.capacity_rename,?ArithmeticSubstitutionCodeSetup.scope_head_rename,?ArithmeticHeadPathHistorySyntax.limit_rename,?ArithmeticTermNodesBounds.limit_rename,?ArithmeticCallSyntax.invoke_rename,?nodes_rename,?context_rename,?seed_rename;reflexivity. Qed.
Lemma exponent_subst n t j sigma : subst_term sigma (exponent n t j)=
 exponent (subst_term sigma n) (subst_term sigma t) (subst_term sigma j).
Proof. unfold exponent;cbn [subst_term];rewrite ?ArithmeticQuadraticEnvelope.value_subst,?value_subst,?numeral_subst,?ArithmeticNumericEnvelopes.head_limit_subst,?ArithmeticScopeModelRecovery.capacity_subst,?ArithmeticSubstitutionCodeSetup.scope_head_subst,?ArithmeticTermNodesBounds.limit_subst,?ArithmeticCallSyntax.invoke_subst,?nodes_subst,?context_subst,?seed_subst;reflexivity. Qed.
Lemma original_bound_rename B n t j rho : rename_term rho (original_bound B n t j)=
 original_bound (rename_term rho B) (rename_term rho n) (rename_term rho t) (rename_term rho j).
Proof. unfold original_bound;cbn [rename_term];rewrite ?ArithmeticQuadraticEnvelope.value_rename,?value_rename,?numeral_rename,?ArithmeticNumericEnvelopes.head_limit_rename,?ArithmeticScopeModelRecovery.capacity_rename,?ArithmeticSubstitutionCodeSetup.scope_head_rename,?ArithmeticHeadPathHistorySyntax.limit_rename,?ArithmeticTermNodesBounds.limit_rename,?ArithmeticCallSyntax.invoke_rename,?nodes_rename,?context_rename,?seed_rename,?exponent_rename;reflexivity. Qed.
Lemma original_bound_subst B n t j sigma : subst_term sigma (original_bound B n t j)=
 original_bound (subst_term sigma B) (subst_term sigma n) (subst_term sigma t) (subst_term sigma j).
Proof. unfold original_bound;cbn [subst_term];rewrite ?ArithmeticQuadraticEnvelope.value_subst,?value_subst,?numeral_subst,?ArithmeticNumericEnvelopes.head_limit_subst,?ArithmeticScopeModelRecovery.capacity_subst,?ArithmeticSubstitutionCodeSetup.scope_head_subst,?ArithmeticTermNodesBounds.limit_subst,?ArithmeticCallSyntax.invoke_subst,?nodes_subst,?context_subst,?seed_subst,?exponent_subst;reflexivity. Qed.
Lemma step_bound_rename P rho : rename_term rho (step_bound P)=
 step_bound (rename_term rho P).
Proof. unfold step_bound;cbn [rename_term];rewrite ?ArithmeticQuadraticEnvelope.value_rename,?value_rename,?numeral_rename,?ArithmeticNumericEnvelopes.head_limit_rename,?ArithmeticScopeModelRecovery.capacity_rename,?ArithmeticSubstitutionCodeSetup.scope_head_rename,?ArithmeticHeadPathHistorySyntax.limit_rename,?ArithmeticTermNodesBounds.limit_rename,?ArithmeticCallSyntax.invoke_rename,?nodes_rename,?context_rename,?seed_rename,?exponent_rename,?original_bound_rename;reflexivity. Qed.
Lemma step_bound_subst P sigma : subst_term sigma (step_bound P)=
 step_bound (subst_term sigma P).
Proof. unfold step_bound,ArithmeticHeadPathHistorySyntax.limit;cbn [subst_term];rewrite ArithmeticNormalStepProgram.query_subst;reflexivity. Qed.
Lemma count_bound_rename B P n t j rho : rename_term rho (count_bound B P n t j)=
 count_bound (rename_term rho B) (rename_term rho P) (rename_term rho n) (rename_term rho t) (rename_term rho j).
Proof. unfold count_bound,ArithmeticTermNodesProgram.query;cbn [rename_term];rewrite ?ArithmeticQuadraticEnvelope.value_rename,?value_rename,?numeral_rename,?ArithmeticNumericEnvelopes.head_limit_rename,?ArithmeticScopeModelRecovery.capacity_rename,?ArithmeticSubstitutionCodeSetup.scope_head_rename,?ArithmeticHeadPathHistorySyntax.limit_rename,?ArithmeticTermNodesBounds.limit_rename,?ArithmeticCallSyntax.invoke_rename,?nodes_rename,?context_rename,?seed_rename,?exponent_rename,?original_bound_rename,?step_bound_rename;reflexivity. Qed.
Lemma count_bound_subst B P n t j sigma : subst_term sigma (count_bound B P n t j)=
 count_bound (subst_term sigma B) (subst_term sigma P) (subst_term sigma n) (subst_term sigma t) (subst_term sigma j).
Proof. unfold count_bound,ArithmeticTermNodesProgram.query;cbn [subst_term];rewrite ?ArithmeticQuadraticEnvelope.value_subst,?value_subst,?numeral_subst,?ArithmeticNumericEnvelopes.head_limit_subst,?ArithmeticScopeModelRecovery.capacity_subst,?ArithmeticSubstitutionCodeSetup.scope_head_subst,?ArithmeticTermNodesBounds.limit_subst,?ArithmeticCallSyntax.invoke_subst,?nodes_subst,?context_subst,?seed_subst,?exponent_subst,?original_bound_subst,?step_bound_subst;reflexivity. Qed.
(** f = original bound/relation, normalized bound/relation, path bound/relation,
    context, source, count, target. The conclusion mentions only the four data fields. *)
Definition inputs (f:nat->term):=
 And (model (f 0) (f 1) (Succ (f 0)))
 (And (ArithmeticNormalizedFacts.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2)))
 (And (ArithmeticHeadPathProgram.model (f 4) (f 3) (Succ (f 2)) (f 5))
 (And (fact (f 1) (Succ (f 0)) Scope [f 6;f 7])
      (ArithmeticHeadPathProgram.fact (f 4) (f 5) (f 6) (f 7) (f 8) (f 9))))).
Definition output (f:nat->term):=ArithmeticPairEnvelope.envelope (exponent (f 6) (f 7) (f 8)) (f 9).
Definition scoped_output (f:nat->term) U:=And
 (fact U (Succ (original_bound (f 0) (f 6) (f 7) (f 8))) Scope [f 6;f 9]) (output f).
Definition original (f:nat->term) U:=model (original_bound (f 0) (f 6) (f 7) (f 8)) U
 (Succ (original_bound (f 0) (f 6) (f 7) (f 8))).
Definition normal (f:nat->term) U Z:=ArithmeticNormalizedFacts.model (f 2) U
 (Succ (original_bound (f 0) (f 6) (f 7) (f 8))) Z (Succ (f 2)).
Definition path (f:nat->term) Z J:=ArithmeticHeadPathProgram.model (f 4) Z (Succ (f 2)) J.
Definition steps (f:nat->term) Z Q:=ArithmeticNormalStepProgram.model (step_bound (f 4)) Z (Succ (f 2)) Q.
Definition counts (f:nat->term) D:=ArithmeticTermNodesProgram.model (count_bound (f 0) (f 4) (f 6) (f 7) (f 8)) D.
Lemma inputs_rename f  rho : rename_formula rho (inputs f )=
 inputs (fun i=>rename_term rho (f i)) .
Proof. unfold inputs;cbn [rename_formula rename_term];rewrite model_rename;cbn [rename_term map];rewrite ?ArithmeticNormalizedFacts.model_rename,?ArithmeticHeadPathProgram.model_rename,?fact_rename,?ArithmeticHeadPathProgram.fact_rename;reflexivity. Qed.
Lemma output_rename f  rho : rename_formula rho (output f )=
 output (fun i=>rename_term rho (f i)) .
Proof. unfold output;cbn [rename_formula rename_term];rewrite ArithmeticCallEnvelope.envelope_rename;cbn [rename_term map];rewrite ?exponent_rename;reflexivity. Qed.
Lemma original_rename f U rho : rename_formula rho (original f U)=
 original (fun i=>rename_term rho (f i)) (rename_term rho U).
Proof. unfold original;cbn [rename_formula rename_term];rewrite model_rename;cbn [rename_term map];rewrite ?original_bound_rename;reflexivity. Qed.
Lemma normal_rename f U Z rho : rename_formula rho (normal f U Z)=
 normal (fun i=>rename_term rho (f i)) (rename_term rho U) (rename_term rho Z).
Proof. unfold normal;cbn [rename_formula rename_term];rewrite ArithmeticNormalizedFacts.model_rename;cbn [rename_term map];rewrite ?original_bound_rename;reflexivity. Qed.
Lemma path_rename f Z J rho : rename_formula rho (path f Z J)=
 path (fun i=>rename_term rho (f i)) (rename_term rho Z) (rename_term rho J).
Proof. unfold path;cbn [rename_formula rename_term];rewrite ArithmeticHeadPathProgram.model_rename;cbn [rename_term map];rewrite ?ArithmeticHeadPathProgram.model_rename;reflexivity. Qed.
Lemma steps_rename f Z Q rho : rename_formula rho (steps f Z Q)=
 steps (fun i=>rename_term rho (f i)) (rename_term rho Z) (rename_term rho Q).
Proof. unfold steps;cbn [rename_formula rename_term];rewrite ArithmeticNormalStepProgram.model_rename;cbn [rename_term map];rewrite ?step_bound_rename;reflexivity. Qed.
Lemma counts_rename f D rho : rename_formula rho (counts f D)=
 counts (fun i=>rename_term rho (f i)) (rename_term rho D).
Proof. unfold counts;cbn [rename_formula rename_term];rewrite ArithmeticTermNodesProgram.model_rename;cbn [rename_term map];rewrite ?count_bound_rename;reflexivity. Qed.
Definition original_cover G B n t j : derives G (Le B (original_bound B n t j)).
Proof. apply extend_right. Defined.
Definition numeral_cover G B n t j : derives G
 (Le (ArithmeticNumericEnvelopes.head_limit (Add (context n t j) (nodes t j))) (original_bound B n t j)).
Proof. eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition scope_cover G B n t j : derives G
 (Le (ArithmeticScopeModelRecovery.capacity (ArithmeticSubstitutionCodeSetup.scope_head (context n t j) (exponent n t j))) (original_bound B n t j)).
Proof. eapply transitive;[apply extend_left|apply extend_left]. Defined.
Definition count_cover G B P n t j : derives G
 (Le (ArithmeticTermNodesProgram.query (original_bound B n t j) (nodes t j)) (count_bound B P n t j)).
Proof.
 eapply transitive;[|apply extend_left].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply extend_right|apply reflexive].
Defined.
Definition source_nodes G B U C D n t
 (MU:derives G (model B U (Succ B))) (MD:derives G (ArithmeticTermNodesProgram.model C D))
 (HC:derives G (Le (ArithmeticTermNodesBounds.limit B) C))
 (HS:derives G (fact U (Succ B) Scope [n;t])) :
 derives G (ArithmeticNormalNodeEnvelope.entry C D t Zero t).
Proof.
 pose proof (ArithmeticTermNodesTotality.total G B U C D n t MU MD HC HS) as EX.
 unfold ArithmeticTermNodesSyntax.result in EX;eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite ArithmeticNormalNodeEnvelope.entry_rename;cbn [rename_term].
 eapply ArithmeticBoundedTermNodes.introduce;[|eapply and_right;eapply and_right;apply here].
 eapply transitive;[eapply and_left;apply here|].
 eapply right_equality;[apply symmetry,ArithmeticQuadraticEnvelope.initial|].
 apply forget_successor,ArithmeticExponentLaws.lower.
Defined.
Definition with_scope G f U Z J Q D
 (HI:derives G (inputs f)) (MU:derives G (original f U)) (MZ:derives G (normal f U Z))
 (MJ:derives G (path f Z J)) (MQ:derives G (steps f Z Q)) (MD:derives G (counts f D)) :
 derives G (scoped_output f U).
Proof.
 pose proof (and_left _ _ _ HI) as MR.
 pose proof (and_left _ _ _ (and_right _ _ _ HI)) as MN.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HI))) as MH.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HI)))) as HS.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HI)))) as HF.
 assert (US:derives G (fact U (Succ (original_bound (f 0) (f 6) (f 7) (f 8))) Scope [f 6;f 7])).
 { eapply ArithmeticModelCarrier.original_fact;[apply original_cover|exact MR|exact MU|exact HS]. }
 pose proof (ArithmeticRelativeModelCarrier.included_models G ArithmeticNormalizedProgram.program
 (f 2) (f 2) (f 1) (Succ (f 0)) U (Succ (original_bound (f 0) (f 6) (f 7) (f 8)))
 (f 3) Z (reflexive G _) (successor_monotone G _ _ (original_cover G _ _ _ _))
 (ArithmeticModelCarrier.original_included G _ _ _ _ (original_cover G _ _ _ _) MR MU) MN MZ) as IZ.
 pose proof (ArithmeticRelativeModelCarrier.included_models G ArithmeticHeadPathProgram.program
 (f 4) (f 4) (f 3) (Succ (f 2)) Z (Succ (f 2)) (f 5) J
 (reflexive G _) (reflexive G _) IZ MH MJ) as IJ.
 assert (HJ:derives G (ArithmeticHeadPathProgram.fact (f 4) J (f 6) (f 7) (f 8) (f 9))).
 { apply and_intro;[eapply and_left;exact HF|].
 eapply ArithmeticPositiveMonotonicity.use_included;[exact IJ|eapply and_left;exact HF|eapply and_right;exact HF]. }
 assert (ND:derives G (ArithmeticNormalNodeEnvelope.models
 (original_bound (f 0) (f 6) (f 7) (f 8)) U (f 2) Z (step_bound (f 4)) Q
 (count_bound (f 0) (f 4) (f 6) (f 7) (f 8)) D (nodes (f 7) (f 8)))).
 { apply and_intro;[exact MU|apply and_intro;[exact MZ|apply and_intro;[exact MQ|apply and_intro;[exact MD|apply extend_left]]]]. }
 assert (CD:derives G (models (original_bound (f 0) (f 6) (f 7) (f 8)) U (f 2) Z
 (step_bound (f 4)) Q (count_bound (f 0) (f 4) (f 6) (f 7) (f 8)) D
 (context (f 6) (f 7) (f 8)) (nodes (f 7) (f 8)) (exponent (f 6) (f 7) (f 8)))).
 { apply and_intro.
 - apply and_intro;[exact MU|apply and_intro;[exact MD|apply and_intro;[apply numeral_cover|apply and_intro;[|apply count_cover]]]].
   apply ArithmeticScopeModelRecovery.data_cover,scope_cover.
 - apply and_intro;[exact MZ|apply and_intro;[exact MQ|apply scope_cover]]. }
 pose proof (ArithmeticUniformHistoryCeiling.result_bound G
 (original_bound (f 0) (f 6) (f 7) (f 8)) U (f 2) Z (step_bound (f 4)) Q
 (count_bound (f 0) (f 4) (f 6) (f 7) (f 8)) D
 (context (f 6) (f 7) (f 8)) (nodes (f 7) (f 8)) (f 7) (seed (f 7)) (f 8) (f 6) (f 7) (f 9)
 ND CD (reflexive G _) (reflexive G _)) as HD.
 assert (HT:derives G (ArithmeticNormalNodeEnvelope.entry
 (count_bound (f 0) (f 4) (f 6) (f 7) (f 8)) D (f 7) Zero (f 7))).
 { eapply source_nodes;[exact MU|exact MD|apply extend_right|exact US]. }
 assert (ET:derives G (entry (original_bound (f 0) (f 6) (f 7) (f 8)) U
 (context (f 6) (f 7) (f 8)) (nodes (f 7) (f 8)) (seed (f 7)) Zero (f 6) (f 7))).
 { apply and_intro;[exact US|].
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticAffineIterationEnvelope.initial|].
 apply forget_successor,ArithmeticExponentLaws.lower. }
 eapply and_right;apply HD;[|exact HT|exact ET].
 eapply ArithmeticHeadPathHistory.construct;[exact MJ|exact MQ|apply reflexive|exact HJ].
Defined.
Definition with_models G f U Z J Q D
 (HI:derives G (inputs f)) (MU:derives G (original f U)) (MZ:derives G (normal f U Z))
 (MJ:derives G (path f Z J)) (MQ:derives G (steps f Z Q)) (MD:derives G (counts f D)) :
 derives G (output f).
Proof. eapply and_right;exact (with_scope G f U Z J Q D HI MU MZ MJ MQ MD). Defined.
End ArithmeticUniformPathEnvelope.
Print Assumptions ArithmeticUniformPathEnvelope.with_models.
