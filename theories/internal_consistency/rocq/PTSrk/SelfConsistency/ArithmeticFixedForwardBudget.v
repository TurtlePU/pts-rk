(** One fixed data ceiling and separate helper carriers for forward iteration. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoveryCapacity ArithmeticRawNormalRecoverySyntax ArithmeticForwardTransitionBounds ArithmeticForwardWorkEnvelope.
Module ArithmeticFixedForwardBudget.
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
Definition nodes b I:=ArithmeticQuadraticEnvelope.value b I.
Lemma nodes_rename b I rho : rename_term rho (nodes b I)=nodes (rename_term rho b) (rename_term rho I).
Proof. unfold nodes;cbn [rename_term];rewrite !ArithmeticQuadraticEnvelope.value_rename;reflexivity. Qed.
Lemma nodes_subst b I sigma : subst_term sigma (nodes b I)=nodes (subst_term sigma b) (subst_term sigma I).
Proof. unfold nodes;cbn [subst_term];rewrite !ArithmeticQuadraticEnvelope.value_subst;reflexivity. Qed.
Definition context b I:=Add b (nodes b I).
Lemma context_rename b I rho : rename_term rho (context b I)=context (rename_term rho b) (rename_term rho I).
Proof. unfold context;cbn [rename_term];rewrite !nodes_rename;reflexivity. Qed.
Lemma context_subst b I sigma : subst_term sigma (context b I)=context (subst_term sigma b) (subst_term sigma I).
Proof. unfold context;cbn [subst_term];rewrite !nodes_subst;reflexivity. Qed.
Definition seed b:=Add b (numeral 16).
Lemma seed_rename b rho : rename_term rho (seed b)=seed (rename_term rho b).
Proof. unfold seed;cbn [rename_term];rewrite !ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma seed_subst b sigma : subst_term sigma (seed b)=seed (subst_term sigma b).
Proof. unfold seed;cbn [subst_term];rewrite !ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Definition exponent b I:=ArithmeticUniformNormalCodeStep.value (context b I) (nodes b I) (seed b) I.
Lemma exponent_rename b I rho : rename_term rho (exponent b I)=exponent (rename_term rho b) (rename_term rho I).
Proof. unfold exponent;cbn [rename_term];rewrite !ArithmeticUniformNormalCodeStep.value_rename,!context_rename,!nodes_rename,!seed_rename;reflexivity. Qed.
Lemma exponent_subst b I sigma : subst_term sigma (exponent b I)=exponent (subst_term sigma b) (subst_term sigma I).
Proof. unfold exponent;cbn [subst_term];rewrite !ArithmeticUniformNormalCodeStep.value_subst,!context_subst,!nodes_subst,!seed_subst;reflexivity. Qed.
Definition raw b I:=Add b (Exp (exponent b I)).
Lemma raw_rename b I rho : rename_term rho (raw b I)=raw (rename_term rho b) (rename_term rho I).
Proof. unfold raw;cbn [rename_term];rewrite !exponent_rename;reflexivity. Qed.
Lemma raw_subst b I sigma : subst_term sigma (raw b I)=raw (subst_term sigma b) (subst_term sigma I).
Proof. unfold raw;cbn [subst_term];rewrite !exponent_subst;reflexivity. Qed.
Definition work b I J:=ArithmeticAffineIterationEnvelope.value (raw b I) J I.
Lemma work_rename b I J rho : rename_term rho (work b I J)=work (rename_term rho b) (rename_term rho I) (rename_term rho J).
Proof. unfold work;cbn [rename_term];rewrite !ArithmeticAffineIterationEnvelope.value_rename,!raw_rename;reflexivity. Qed.
Lemma work_subst b I J sigma : subst_term sigma (work b I J)=work (subst_term sigma b) (subst_term sigma I) (subst_term sigma J).
Proof. unfold work;cbn [subst_term];rewrite !ArithmeticAffineIterationEnvelope.value_subst,!raw_subst;reflexivity. Qed.
Definition fields b I J:=Add (raw b I) (Add I (work b I J)).
Lemma fields_rename b I J rho : rename_term rho (fields b I J)=fields (rename_term rho b) (rename_term rho I) (rename_term rho J).
Proof. unfold fields;cbn [rename_term];rewrite !raw_rename,!work_rename;reflexivity. Qed.
Lemma fields_subst b I J sigma : subst_term sigma (fields b I J)=fields (subst_term sigma b) (subst_term sigma I) (subst_term sigma J).
Proof. unfold fields;cbn [subst_term];rewrite !raw_subst,!work_subst;reflexivity. Qed.
Definition scope_query b I:=invoke Scope [raw b I;raw b I].
Lemma scope_query_rename b I rho : rename_term rho (scope_query b I)=scope_query (rename_term rho b) (rename_term rho I).
Proof. unfold scope_query;rewrite invoke_rename;cbn [map];rewrite !raw_rename;reflexivity. Qed.
Lemma scope_query_subst b I sigma : subst_term sigma (scope_query b I)=scope_query (subst_term sigma b) (subst_term sigma I).
Proof. unfold scope_query;rewrite invoke_subst;cbn [map];rewrite !raw_subst;reflexivity. Qed.
Definition common b I J:=Add (raw b I) (Add (ArithmeticTermTowerBounds.iterate ArithmeticStandardRecoveryCapacity.fixed_height (fields b I J)) (Add (ArithmeticRawNormalRecoverySyntax.limit (scope_query b I)) (ArithmeticScopeModelRecovery.capacity (scope_query b I)))).
Lemma common_rename b I J rho : rename_term rho (common b I J)=common (rename_term rho b) (rename_term rho I) (rename_term rho J).
Proof. unfold common;cbn [rename_term];rewrite !raw_rename,!ArithmeticTermTowerBounds.iterate_rename,!fields_rename,!ArithmeticRawNormalRecoverySyntax.limit_rename,!scope_query_rename,!ArithmeticScopeModelRecovery.capacity_rename;reflexivity. Qed.
Lemma common_subst b I J sigma : subst_term sigma (common b I J)=common (subst_term sigma b) (subst_term sigma I) (subst_term sigma J).
Proof. unfold common;cbn [subst_term];rewrite !raw_subst,!ArithmeticTermTowerBounds.iterate_subst,!fields_subst,!ArithmeticRawNormalRecoverySyntax.limit_subst,!scope_query_subst,!ArithmeticScopeModelRecovery.capacity_subst;reflexivity. Qed.
Definition step b I J:=ArithmeticForwardTransitionBounds.target (common b I J).
Lemma step_rename b I J rho : rename_term rho (step b I J)=step (rename_term rho b) (rename_term rho I) (rename_term rho J).
Proof. unfold step;cbn [rename_term];rewrite !ArithmeticForwardTransitionBounds.target_rename,!common_rename;reflexivity. Qed.
Lemma step_subst b I J sigma : subst_term sigma (step b I J)=step (subst_term sigma b) (subst_term sigma I) (subst_term sigma J).
Proof. unfold step;cbn [subst_term];rewrite !ArithmeticForwardTransitionBounds.target_subst,!common_subst;reflexivity. Qed.
Definition original b I J:=Add (common b I J) (Add (step b I J) (Add (ArithmeticNumericEnvelopes.head_limit (Add (context b I) (nodes b I))) (ArithmeticScopeModelRecovery.capacity (ArithmeticSubstitutionCodeSetup.scope_head (context b I) (exponent b I))))).
Lemma original_rename b I J rho : rename_term rho (original b I J)=original (rename_term rho b) (rename_term rho I) (rename_term rho J).
Proof. unfold original;repeat progress (cbn [rename_term map];rewrite ?common_rename,?step_rename,?ArithmeticNumericEnvelopes.head_limit_rename,?context_rename,?nodes_rename,?ArithmeticScopeModelRecovery.capacity_rename,?ArithmeticSubstitutionCodeSetup.scope_head_rename,?exponent_rename);reflexivity. Qed.
Lemma original_subst b I J sigma : subst_term sigma (original b I J)=original (subst_term sigma b) (subst_term sigma I) (subst_term sigma J).
Proof. unfold original;repeat progress (cbn [subst_term map];rewrite ?common_subst,?step_subst,?ArithmeticNumericEnvelopes.head_limit_subst,?context_subst,?nodes_subst,?ArithmeticScopeModelRecovery.capacity_subst,?ArithmeticSubstitutionCodeSetup.scope_head_subst,?exponent_subst);reflexivity. Qed.
Definition counts b I J:=Add (ArithmeticTermNodesBounds.limit (original b I J)) (ArithmeticTermNodesProgram.query (Add (original b I J) (step b I J)) (nodes b I)).
Lemma counts_rename b I J rho : rename_term rho (counts b I J)=counts (rename_term rho b) (rename_term rho I) (rename_term rho J).
Proof. unfold counts;unfold ArithmeticTermNodesProgram.query;repeat progress (cbn [rename_term map];rewrite ?ArithmeticTermNodesBounds.limit_rename,?original_rename,?invoke_rename,?step_rename,?nodes_rename);reflexivity. Qed.
Lemma counts_subst b I J sigma : subst_term sigma (counts b I J)=counts (subst_term sigma b) (subst_term sigma I) (subst_term sigma J).
Proof. unfold counts;unfold ArithmeticTermNodesProgram.query;repeat progress (cbn [subst_term map];rewrite ?ArithmeticTermNodesBounds.limit_subst,?original_subst,?invoke_subst,?step_subst,?nodes_subst);reflexivity. Qed.
Definition raw_common G b I J : derives G (Le (raw b I) (common b I J)).
Proof. apply extend_right. Defined.
Definition common_original G b I J : derives G (Le (common b I J) (original b I J)).
Proof. apply extend_right. Defined.
Definition step_original G b I J : derives G (Le (step b I J) (original b I J)).
Proof. eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition common_step G b I J : derives G (Le (common b I J) (step b I J)).
Proof. eapply transitive;[apply ArithmeticForwardTransitionBounds.source_in_align|apply ArithmeticForwardTransitionBounds.align_in_target]. Defined.
Definition numeral_cover G b I J : derives G (Le (ArithmeticNumericEnvelopes.head_limit (Add (context b I) (nodes b I))) (original b I J)).
Proof. eapply transitive;[apply extend_right|eapply transitive;apply extend_left]. Defined.
Definition helper_scope_cover G b I J : derives G (Le (ArithmeticScopeModelRecovery.capacity (ArithmeticSubstitutionCodeSetup.scope_head (context b I) (exponent b I))) (original b I J)).
Proof. eapply transitive;[apply extend_left|eapply transitive;apply extend_left]. Defined.
Definition counts_total G b I J : derives G (Le (ArithmeticTermNodesBounds.limit (original b I J)) (counts b I J)).
Proof. apply extend_right. Defined.
Definition counts_step G b I J : derives G (ArithmeticWeakTargetNodesSyntax.capacity (original b I J) (step b I J) (counts b I J) (nodes b I)).
Proof. apply extend_left. Defined.
Definition normal_cover G b I J : derives G (Le (ArithmeticRawNormalRecoverySyntax.limit (scope_query b I)) (common b I J)).
Proof. eapply transitive;[apply extend_right|eapply transitive;apply extend_left]. Defined.
Definition scope_cover G b I J : derives G (Le (ArithmeticScopeModelRecovery.capacity (scope_query b I)) (common b I J)).
Proof. eapply transitive;[apply extend_left|eapply transitive;apply extend_left]. Defined.
Definition standard_cover G b I J n t j (HN:derives G (Le n (fields b I J)))
 (HT:derives G (Le t (fields b I J))) (HJ:derives G (Le j (fields b I J))) :
 derives G (Le (ArithmeticStandardRecoveryCapacity.limit n t j) (common b I J)).
Proof. eapply transitive;
 [exact (ArithmeticStandardRecoveryCapacity.tower_bound G (fields b I J) n t j HN HT HJ)|].
 eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition context_room G b I n (HN:derives G (Le n b)) : derives G (Le (Add n (nodes b I)) (context b I)).
Proof. apply ArithmeticAdditionOrder.left_monotone;exact HN. Defined.
Definition code_raw G b I p t (HP:derives G (Le p I))
 (HT:derives G (ArithmeticPairEnvelope.envelope (ArithmeticUniformNormalCodeStep.value (context b I) (nodes b I) (seed b) p) t)) :
 derives G (Le t (raw b I)).
Proof. eapply transitive;[|apply extend_left].
 eapply transitive;[apply extend_right|].
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticAffineIterationEnvelope.monotone;exact HP|exact HT]. Defined.
Definition work_bound G b I J p j (HP:derives G (Le p I))
 (HJ:derives G (Le j (ArithmeticAffineIterationEnvelope.value (raw b I) J p))) : derives G (Le j (work b I J)).
Proof. eapply transitive;[exact HJ|apply ArithmeticAffineIterationEnvelope.monotone;exact HP]. Defined.
Definition scope_head_bound G b I n t (HN:derives G (Le n (raw b I))) (HT:derives G (Le t (raw b I))) :
 derives G (Le (invoke Scope [n;t]) (scope_query b I)).
Proof. apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HN|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HT|apply reflexive]. Defined.
Definition seed_raw G b I : derives G (Le b (raw b I)).
Proof. apply extend_right. Defined.
Definition raw_fields G b I J : derives G (Le (raw b I) (fields b I J)).
Proof. apply extend_right. Defined.
Definition count_fields G b I J : derives G (Le I (fields b I J)).
Proof. eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition work_fields G b I J : derives G (Le (work b I J) (fields b I J)).
Proof. eapply transitive;apply extend_left. Defined.
Definition fields_common G b I J : derives G (Le (fields b I J) (common b I J)).
Proof. eapply transitive;[apply ArithmeticTermTowerBounds.increasing|].
 eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition count_step G b I J : derives G (Le I (step b I J)).
Proof. eapply transitive;[apply count_fields|eapply transitive;[apply fields_common|apply common_step]]. Defined.
Definition seed_step G b I J : derives G (Le b (step b I J)).
Proof. eapply transitive;[apply seed_raw|eapply transitive;[apply raw_common|apply common_step]]. Defined.
End ArithmeticFixedForwardBudget.
Print Assumptions ArithmeticFixedForwardBudget.standard_cover.
Print Assumptions ArithmeticFixedForwardBudget.counts_step.
Print Assumptions ArithmeticFixedForwardBudget.code_raw.
