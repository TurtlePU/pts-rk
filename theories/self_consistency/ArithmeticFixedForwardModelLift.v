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
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardModels.
Module ArithmeticFixedForwardModelLift.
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
Import ArithmeticFixedForwardModels.ArithmeticFixedForwardModels ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity.
Definition normal_included G b I J R N H S U V K X Q D U0 V0 K0 X0
 (HM:derives G (models b I J R N H S U V K X Q D))
 (MC:derives G (ArithmeticStandardChainSyntax.common (step b I J) U0 V0 K0 X0)) : derives G (included V0 V (Succ (step b I J))).
Proof.
 eapply (ArithmeticRelativeModelCarrier.included_models _ ArithmeticNormalizedProgram.program);
 [apply reflexive|apply successor_monotone,step_original| | |].
 - eapply ArithmeticModelCarrier.original_included;[apply step_original| |exact (original_model G b I J R N H S U V K X Q D HM)].
   exact (ArithmeticStandardChainSyntax.original G _ _ _ _ U0 V0 K0 X0 MC).
 - exact (ArithmeticStandardChainSyntax.normal G _ _ _ _ U0 V0 K0 X0 MC).
 - exact (normal_model G b I J R N H S U V K X Q D HM).
Defined.
Definition head_included G b I J R N H S U V K X Q D U0 V0 K0 X0
 (HM:derives G (models b I J R N H S U V K X Q D))
 (MC:derives G (ArithmeticStandardChainSyntax.common (step b I J) U0 V0 K0 X0)) : derives G (included K0 K (Succ (step b I J))).
Proof.
 eapply (ArithmeticRelativeModelCarrier.included_models _ ArithmeticHeadPathProgram.program);
 [apply reflexive|apply reflexive|exact (normal_included G b I J R N H S U V K X Q D U0 V0 K0 X0 HM MC)|
 exact (ArithmeticStandardChainSyntax.head G _ _ _ _ U0 V0 K0 X0 MC)|exact (head_model G b I J R N H S U V K X Q D HM)].
Defined.
Definition standard_included G b I J R N H S U V K X Q D U0 V0 K0 X0
 (HM:derives G (models b I J R N H S U V K X Q D))
 (MC:derives G (ArithmeticStandardChainSyntax.common (step b I J) U0 V0 K0 X0)) : derives G (included X0 X (Succ (step b I J))).
Proof.
 eapply (ArithmeticRelativeModelCarrier.included_models _ ArithmeticStandardProgram.program);
 [apply reflexive|apply reflexive|exact (head_included G b I J R N H S U V K X Q D U0 V0 K0 X0 HM MC)|
 exact (ArithmeticStandardChainSyntax.standard G _ _ _ _ U0 V0 K0 X0 MC)|exact (standard_model G b I J R N H S U V K X Q D HM)].
Defined.
Definition standard_fact G b I J R N H S U V K X Q D U0 V0 K0 X0 n t j u
 (HM:derives G (models b I J R N H S U V K X Q D))
 (MC:derives G (ArithmeticStandardChainSyntax.common (step b I J) U0 V0 K0 X0))
 (HF:derives G (ArithmeticStandardProgram.fact (step b I J) X0 n t j u)) :
 derives G (ArithmeticStandardProgram.fact (step b I J) X n t j u).
Proof. apply and_intro;[eapply and_left;exact HF|].
 eapply use_included;[exact (standard_included G b I J R N H S U V K X Q D U0 V0 K0 X0 HM MC)|eapply and_left;exact HF|eapply and_right;exact HF]. Defined.
Definition step_fact G b I J R N H S U V K X Q D U0 V0 K0 X0 Q0 n t u
 (HM:derives G (models b I J R N H S U V K X Q D))
 (MC:derives G (ArithmeticStandardChainSyntax.common (step b I J) U0 V0 K0 X0))
 (MQ:derives G (ArithmeticNormalStepProgram.model (step b I J) V0 (Succ (step b I J)) Q0))
 (HF:derives G (ArithmeticNormalStepProgram.fact (step b I J) Q0 ArithmeticNormalStepProgram.Step [n;t;u])) :
 derives G (ArithmeticNormalStepProgram.fact (step b I J) Q ArithmeticNormalStepProgram.Step [n;t;u]).
Proof.
 assert (INC:derives G (included Q0 Q (Succ (step b I J)))).
 { eapply (ArithmeticRelativeModelCarrier.included_models _ ArithmeticNormalStepProgram.program);
   [apply reflexive|apply reflexive|exact (normal_included G b I J R N H S U V K X Q D U0 V0 K0 X0 HM MC)|exact MQ|exact (step_model G b I J R N H S U V K X Q D HM)]. }
 apply and_intro;[eapply and_left;exact HF|].
 eapply use_included;[exact INC|eapply and_left;exact HF|eapply and_right;exact HF].
Defined.
Definition main_scope G b I J R N H S U V K X Q D n t
 (HM:derives G (models b I J R N H S U V K X Q D))
 (HF:derives G (fact R (Succ (common b I J)) Scope [n;t])) :
 derives G (fact U (Succ (original b I J)) Scope [n;t]).
Proof. eapply ArithmeticModelCarrier.original_fact;
 [apply common_original|exact (ArithmeticStandardChainSyntax.original G _ _ _ _ R N H S (main G b I J R N H S U V K X Q D HM))|exact (original_model G b I J R N H S U V K X Q D HM)|exact HF]. Defined.
Definition recover_scope G b I J R N H S U V K X Q D n t
 (HM:derives G (models b I J R N H S U V K X Q D))
 (HF:derives G (fact U (Succ (original b I J)) Scope [n;t]))
 (HN:derives G (Le n (raw b I))) (HT:derives G (Le t (raw b I))) :
 derives G (fact R (Succ (common b I J)) Scope [n;t]).
Proof. eapply (ArithmeticScopeModelRecovery.recover G (original b I J) U (common b I J) R (scope_query b I) n t);
 [exact (original_model G b I J R N H S U V K X Q D HM)|exact (ArithmeticStandardChainSyntax.original G _ _ _ _ R N H S (main G b I J R N H S U V K X Q D HM))|apply scope_cover|exact HF|apply scope_head_bound;assumption]. Defined.
Definition recover_standard G b I J R N H S U V K X Q D U0 V0 K0 X0 n t j u
 (HM:derives G (models b I J R N H S U V K X Q D))
 (MC:derives G (ArithmeticStandardChainSyntax.common (step b I J) U0 V0 K0 X0))
 (SC:derives G (fact U (Succ (original b I J)) Scope [n;t]))
 (HF:derives G (ArithmeticStandardProgram.fact (step b I J) X0 n t j u))
 (HN:derives G (Le n (fields b I J))) (HT:derives G (Le t (fields b I J))) (HJ:derives G (Le j (fields b I J))) :
 derives G (And (fact R (Succ (common b I J)) Scope [n;u]) (ArithmeticStandardProgram.fact (common b I J) S n t j u)).
Proof.
 pose proof (main G b I J R N H S U V K X Q D HM) as MA.
 eapply and_right;eapply (ArithmeticStandardRecoveryCapacity.recover G (original b I J) U (step b I J) V (step b I J) K (step b I J) X (common b I J) R N H S n t j u).
 - exact (original_model G b I J R N H S U V K X Q D HM).
 - exact (normal_model G b I J R N H S U V K X Q D HM).
 - exact (head_model G b I J R N H S U V K X Q D HM).
 - exact (standard_model G b I J R N H S U V K X Q D HM).
 - exact SC.
 - exact (standard_fact G b I J R N H S U V K X Q D U0 V0 K0 X0 n t j u HM MC HF).
 - exact (ArithmeticStandardChainSyntax.original G _ _ _ _ R N H S MA).
 - exact (ArithmeticStandardChainSyntax.normal G _ _ _ _ R N H S MA).
 - exact (ArithmeticStandardChainSyntax.head G _ _ _ _ R N H S MA).
 - exact (ArithmeticStandardChainSyntax.standard G _ _ _ _ R N H S MA).
 - apply standard_cover;assumption.
Defined.
End ArithmeticFixedForwardModelLift.
Print Assumptions ArithmeticFixedForwardModelLift.step_fact.
Print Assumptions ArithmeticFixedForwardModelLift.recover_standard.
