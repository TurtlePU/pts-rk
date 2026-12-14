(** Assemble the genuine fixed forward/history models and raw input bounds. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardBranchReserve ArithmeticUniformNormalCodeStep ArithmeticQuadraticEnvelope ArithmeticTermNodesProgram ArithmeticStrongInduction ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardBudget ArithmeticFixedForwardModels ArithmeticNormalNodeEnvelope ArithmeticForwardState ArithmeticNormalHistorySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticAffineIterationEnvelope ArithmeticStandardBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardInitial ArithmeticFixedForwardIteration ArithmeticFixedForwardInvariant ArithmeticFixedHistoryBudget ArithmeticFixedHistorySyntax ArithmeticFixedHistoryReadback ArithmeticFixedHistoryInitial ArithmeticFixedStandardReadback ArithmeticStandardRecoveryCapacity ArithmeticTermTowerBounds ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticDomainDeductions ArithmeticSuccessorDeductions ArithmeticClauseAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticElementaryForwardSyntax ArithmeticStandardChainSyntax ArithmeticNormalStepProgram ArithmeticTermNodesProgram ArithmeticRelativeModelCarrier ArithmeticFixedForwardSyntax.
Module ArithmeticElementaryForwardModels.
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
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticClauseAssignments.ArithmeticClauseAssignments.

Import ArithmeticElementaryForwardSyntax.ArithmeticElementaryForwardSyntax.
Definition base (f g:nat->term):=And
 (ArithmeticStandardChainSyntax.common (main f) (g 0) (g 1) (g 2) (g 3))
 (And (ArithmeticStandardChainSyntax.chain (original f) (steps f) (steps f) (steps f) (g 4) (g 5) (g 6) (g 7))
 (And (ArithmeticTermNodesProgram.model (counts f) (g 8))
 (ArithmeticStandardChainSyntax.common (history_carrier f) (g 9) (g 10) (g 11) (g 12)))).
Lemma base_rename f g rho : rename_formula rho (base f g)=base (fun z=>rename_term rho (f z)) (fun z=>rename_term rho (g z)).
Proof.
 unfold base;cbn [rename_formula].
 rewrite (ArithmeticStandardChainSyntax.common_rename (main f) (g 0) (g 1) (g 2) (g 3) rho).
 rewrite (ArithmeticStandardChainSyntax.chain_rename (original f) (steps f) (steps f) (steps f) (g 4) (g 5) (g 6) (g 7) rho).
 rewrite (ArithmeticTermNodesProgram.model_rename (counts f) (g 8) rho).
 rewrite (ArithmeticStandardChainSyntax.common_rename (history_carrier f) (g 9) (g 10) (g 11) (g 12) rho).
 rewrite main_rename,original_rename,steps_rename,counts_rename,history_carrier_rename;reflexivity.
Qed.
Definition forward_models G f g (HB:derives G (base f g))
 (HQ:derives G (ArithmeticNormalStepProgram.model (steps f) (g 5) (Succ (steps f)) (g 13))) :
 derives G (ArithmeticFixedForwardModels.models (seed f) (f 7) (f 9) (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 13) (g 8)).
Proof. unfold ArithmeticFixedForwardModels.models;apply and_intro;[eapply and_left;exact HB|].
 apply and_intro;[eapply and_left;eapply and_right;exact HB|].
 apply and_intro;[exact HQ|eapply and_left;do 2 eapply and_right;exact HB]. Defined.
Definition history_models G f g (HB:derives G (base f g))
 (HQ:derives G (ArithmeticNormalStepProgram.model (steps f) (g 5) (Succ (steps f)) (g 13)))
 (HK:derives G (ArithmeticNormalStepProgram.model (history_carrier f) (g 10) (Succ (history_carrier f)) (g 14))) :
 derives G (ArithmeticFixedHistorySyntax.models (history f g)).
Proof.
 pose proof (forward_models G f g HB HQ) as HM.
 unfold ArithmeticFixedHistorySyntax.models;apply and_intro.
 - exact (ArithmeticFixedForwardModels.original_model G _ _ _ _ _ _ _ _ _ _ _ _ _ HM).
 - apply and_intro;[exact (ArithmeticFixedForwardModels.normal_model G _ _ _ _ _ _ _ _ _ _ _ _ _ HM)|].
   apply and_intro;[exact HQ|apply and_intro;[do 3 eapply and_right;exact HB|exact HK]].
Defined.
Definition context_seed G f : derives G (Le (f 5) (seed f)).
Proof. apply extend_right. Defined.
Definition source_seed G f : derives G (Le (f 6) (seed f)).
Proof. eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition endpoint_seed G f : derives G (Le (f 8) (seed f)).
Proof. eapply transitive;[apply extend_right|eapply transitive;apply extend_left]. Defined.
Definition target_seed G f : derives G (Le (f 10) (seed f)).
Proof. eapply transitive;[apply extend_left|eapply transitive;apply extend_left]. Defined.
Definition forward_conditions G f g (HB:derives G (base f g))
 (HQ:derives G (ArithmeticNormalStepProgram.model (steps f) (g 5) (Succ (steps f)) (g 13))) :
 derives G (ArithmeticFixedForwardSyntax.conditions (forward f g)).
Proof. unfold ArithmeticFixedForwardSyntax.conditions;apply and_intro;[exact (forward_models G f g HB HQ)|].
 apply and_intro;[apply context_seed|apply endpoint_seed]. Defined.
Definition normal_target G f g (HB:derives G (base f g))
 (HQ:derives G (ArithmeticNormalStepProgram.model (steps f) (g 5) (Succ (steps f)) (g 13)))
 (HN:derives G (ArithmeticNormalizedFacts.fact (g 1) (Succ (main f)) ArithmeticNormalizedProgram.Normal [f 5;f 8])) :
 derives G (ArithmeticNormalizedFacts.fact (g 5) (Succ (steps f)) ArithmeticNormalizedProgram.Normal [f 5;f 8]).
Proof.
 pose proof (forward_models G f g HB HQ) as HM.
 pose proof (ArithmeticFixedForwardModels.main G _ _ _ _ _ _ _ _ _ _ _ _ _ HM) as MC.
 eapply (ArithmeticRelativeModelCarrier.two_model_fact G (main f) (steps f) (main f) (original f) (g 0) (g 4) (g 1) (g 5) ArithmeticNormalizedProgram.Normal [f 5;f 8]).
 - apply ArithmeticFixedForwardBudget.common_step.
 - apply ArithmeticFixedForwardBudget.common_original.
 - exact (ArithmeticStandardChainSyntax.original G _ _ _ _ _ _ _ _ MC).
 - exact (ArithmeticFixedForwardModels.original_model G _ _ _ _ _ _ _ _ _ _ _ _ _ HM).
 - exact (ArithmeticStandardChainSyntax.normal G _ _ _ _ _ _ _ _ MC).
 - exact (ArithmeticFixedForwardModels.normal_model G _ _ _ _ _ _ _ _ _ _ _ _ _ HM).
 - exact HN.
Defined.
End ArithmeticElementaryForwardModels.
Print Assumptions ArithmeticElementaryForwardModels.history_models.
Print Assumptions ArithmeticElementaryForwardModels.normal_target.
