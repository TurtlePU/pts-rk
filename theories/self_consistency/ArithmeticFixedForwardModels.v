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
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardBudget ArithmeticStandardChainSyntax ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup.
Module ArithmeticFixedForwardModels.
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
Import ArithmeticFixedForwardBudget.ArithmeticFixedForwardBudget.
Definition models b I J R N H S U V K X Q D:=And
 (ArithmeticStandardChainSyntax.common (common b I J) R N H S)
 (And (ArithmeticStandardChainSyntax.chain (original b I J) (step b I J) (step b I J) (step b I J) U V K X)
 (And (ArithmeticNormalStepProgram.model (step b I J) V (Succ (step b I J)) Q)
 (ArithmeticTermNodesProgram.model (counts b I J) D))).
Lemma models_rename b I J R N H S U V K X Q D rho : rename_formula rho (models b I J R N H S U V K X Q D)=models (rename_term rho b) (rename_term rho I) (rename_term rho J) (rename_term rho R) (rename_term rho N) (rename_term rho H) (rename_term rho S) (rename_term rho U) (rename_term rho V) (rename_term rho K) (rename_term rho X) (rename_term rho Q) (rename_term rho D).
Proof. unfold models;cbn [rename_formula];rewrite ArithmeticStandardChainSyntax.common_rename,ArithmeticStandardChainSyntax.chain_rename,ArithmeticNormalStepProgram.model_rename,ArithmeticTermNodesProgram.model_rename;cbn [rename_term];rewrite !common_rename,!original_rename,!step_rename,!counts_rename;reflexivity. Qed.
Lemma models_subst b I J R N H S U V K X Q D sigma : subst_formula sigma (models b I J R N H S U V K X Q D)=models (subst_term sigma b) (subst_term sigma I) (subst_term sigma J) (subst_term sigma R) (subst_term sigma N) (subst_term sigma H) (subst_term sigma S) (subst_term sigma U) (subst_term sigma V) (subst_term sigma K) (subst_term sigma X) (subst_term sigma Q) (subst_term sigma D).
Proof. unfold models;cbn [subst_formula];rewrite ArithmeticStandardChainSyntax.common_subst,ArithmeticStandardChainSyntax.chain_subst,ArithmeticNormalStepProgram.model_subst,ArithmeticTermNodesProgram.model_subst;cbn [subst_term];rewrite !common_subst,!original_subst,!step_subst,!counts_subst;reflexivity. Qed.
Lemma models_bounded b I J R N H S U V K X Q D : bounded (models b I J R N H S U V K X Q D).
Proof. apply bounded_and;[apply ArithmeticStandardChainSyntax.common_bounded|].
 apply bounded_and;[apply ArithmeticStandardChainSyntax.chain_bounded|].
 apply bounded_and;[apply ArithmeticNormalStepProgram.model_bounded|apply ArithmeticTermNodesProgram.model_bounded]. Qed.
Definition main G b I J R N H S U V K X Q D (HM:derives G (models b I J R N H S U V K X Q D)) : derives G (ArithmeticStandardChainSyntax.common (common b I J) R N H S).
Proof. eapply and_left;exact HM. Defined.
Definition helper G b I J R N H S U V K X Q D (HM:derives G (models b I J R N H S U V K X Q D)) : derives G (ArithmeticStandardChainSyntax.chain (original b I J) (step b I J) (step b I J) (step b I J) U V K X).
Proof. eapply and_left;eapply and_right;exact HM. Defined.
Definition step_model G b I J R N H S U V K X Q D (HM:derives G (models b I J R N H S U V K X Q D)) : derives G (ArithmeticNormalStepProgram.model (step b I J) V (Succ (step b I J)) Q).
Proof. eapply and_left;do 2 eapply and_right;exact HM. Defined.
Definition count_model G b I J R N H S U V K X Q D (HM:derives G (models b I J R N H S U V K X Q D)) : derives G (ArithmeticTermNodesProgram.model (counts b I J) D).
Proof. do 3 eapply and_right;exact HM. Defined.
Definition original_model G b I J R N H S U V K X Q D (HM:derives G (models b I J R N H S U V K X Q D)) : derives G (ArithmeticCheckerFacts.model (original b I J) U (Succ (original b I J))).
Proof. exact (ArithmeticStandardChainSyntax.original G _ _ _ _ U V K X (helper G b I J R N H S U V K X Q D HM)). Defined.
Definition normal_model G b I J R N H S U V K X Q D (HM:derives G (models b I J R N H S U V K X Q D)) : derives G (ArithmeticNormalizedFacts.model (step b I J) U (Succ (original b I J)) V (Succ (step b I J))).
Proof. exact (ArithmeticStandardChainSyntax.normal G _ _ _ _ U V K X (helper G b I J R N H S U V K X Q D HM)). Defined.
Definition head_model G b I J R N H S U V K X Q D (HM:derives G (models b I J R N H S U V K X Q D)) : derives G (ArithmeticHeadPathProgram.model (step b I J) V (Succ (step b I J)) K).
Proof. exact (ArithmeticStandardChainSyntax.head G _ _ _ _ U V K X (helper G b I J R N H S U V K X Q D HM)). Defined.
Definition standard_model G b I J R N H S U V K X Q D (HM:derives G (models b I J R N H S U V K X Q D)) : derives G (ArithmeticStandardProgram.model (step b I J) K (Succ (step b I J)) X).
Proof. exact (ArithmeticStandardChainSyntax.standard G _ _ _ _ U V K X (helper G b I J R N H S U V K X Q D HM)). Defined.
Definition node_models G b I J R N H S U V K X Q D (HM:derives G (models b I J R N H S U V K X Q D)) :
 derives G (ArithmeticNormalNodeEnvelope.models (original b I J) U (step b I J) V (step b I J) Q (counts b I J) D (nodes b I)).
Proof. unfold ArithmeticNormalNodeEnvelope.models.
 apply and_intro;[exact (original_model G b I J R N H S U V K X Q D HM)|].
 apply and_intro;[exact (normal_model G b I J R N H S U V K X Q D HM)|].
 apply and_intro;[exact (step_model G b I J R N H S U V K X Q D HM)|].
 apply and_intro;[exact (count_model G b I J R N H S U V K X Q D HM)|apply counts_step].
Defined.
Definition code_models G b I J R N H S U V K X Q D (HM:derives G (models b I J R N H S U V K X Q D)) :
 derives G (ArithmeticUniformNormalCodeStep.models (original b I J) U (step b I J) V (step b I J) Q (counts b I J) D (context b I) (nodes b I) (exponent b I)).
Proof. unfold ArithmeticUniformNormalCodeStep.models;apply and_intro.
 - unfold ArithmeticSubstitutionCodeSetup.models.
   apply and_intro;[exact (original_model G b I J R N H S U V K X Q D HM)|].
   apply and_intro;[exact (count_model G b I J R N H S U V K X Q D HM)|].
   apply and_intro;[apply numeral_cover|].
   apply and_intro;[eapply transitive;[apply extend_right|apply helper_scope_cover]|].
   eapply transitive;[|exact (counts_step G b I J)].
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply extend_right|apply reflexive].
 - apply and_intro;[exact (normal_model G b I J R N H S U V K X Q D HM)|].
   apply and_intro;[exact (step_model G b I J R N H S U V K X Q D HM)|apply helper_scope_cover].
Defined.
End ArithmeticFixedForwardModels.
Print Assumptions ArithmeticFixedForwardModels.node_models.
Print Assumptions ArithmeticFixedForwardModels.code_models.
