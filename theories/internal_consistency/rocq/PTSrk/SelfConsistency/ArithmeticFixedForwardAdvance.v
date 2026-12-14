(** Fixed helper models and bounded raw/code/work state for forward iteration. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardBranchReserve ArithmeticUniformNormalCodeStep ArithmeticQuadraticEnvelope ArithmeticTermNodesProgram ArithmeticStrongInduction ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardBudget ArithmeticFixedForwardModels ArithmeticNormalNodeEnvelope ArithmeticForwardState ArithmeticNormalHistorySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticAffineIterationEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardSyntax ArithmeticFixedForwardModelLift ArithmeticBoundedTermNodes ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticDomainDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardInvariant ArithmeticCountedForwardTransitionSyntax ArithmeticForwardTransitionSyntax ArithmeticNormalStepProgram ArithmeticStandardChainSyntax ArithmeticForwardWorkEnvelope.
Module ArithmeticFixedForwardAdvance.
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
Import ArithmeticFixedForwardBudget.ArithmeticFixedForwardBudget.
Import ArithmeticFixedForwardSyntax.ArithmeticFixedForwardSyntax ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Import ArithmeticFixedForwardInvariant.ArithmeticFixedForwardInvariant.
Definition advance G f i t u p j R1 N1 H1 S1 Q1 s v a d
 (HC:derives G (conditions f)) (HS:derives G (state f i t u p j))
 (HT:derives G (ArithmeticCountedForwardTransitionSyntax.point (common (f 0) (f 1) (f 2)) (f 13) t i (f 14) j u R1 N1 H1 S1 Q1 s v a d)) :
 derives G (And (state f a s v (Succ p) d) (And (Eq i (Succ a))
 (ArithmeticNormalStepProgram.fact (step (f 0) (f 1) (f 2)) (f 11) ArithmeticNormalStepProgram.Step [f 13;u;v]))).
Proof.
 pose proof (models G f HC) as HM.
 pose proof (and_left _ _ _ HT) as OP.
 pose proof (ArithmeticForwardTransitionSyntax.state G (common (f 0) (f 1) (f 2)) (f 13) t i (f 14) u R1 N1 H1 S1 Q1 s v a d OP) as NEXT.
 pose proof (ArithmeticForwardState.models G (step (f 0) (f 1) (f 2)) R1 N1 H1 S1 (f 13) s a (f 14) d v NEXT) as MC.
 pose proof (ArithmeticForwardTransitionSyntax.step_model G (common (f 0) (f 1) (f 2)) (f 13) t i (f 14) u R1 N1 H1 S1 Q1 s v a d OP) as MQ.
 pose proof (ArithmeticForwardTransitionSyntax.decrease G (common (f 0) (f 1) (f 2)) (f 13) t i (f 14) u R1 N1 H1 S1 Q1 s v a d OP) as HE.
 pose proof (advance_clock G p i a (f 1) (clock_bound G f i t u p j HS) HE) as CI.
 assert (PP:derives G (Le (Succ p) (f 1))) by (eapply transitive;[apply extend_right|exact CI]).
 assert (PA:derives G (Le a (f 1))) by (eapply transitive;[apply extend_left|exact CI]).
 pose proof (ArithmeticFixedForwardModelLift.step_fact G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) R1 N1 H1 S1 Q1 (f 13) t s HM MC MQ (ArithmeticForwardTransitionSyntax.source_step G (common (f 0) (f 1) (f 2)) (f 13) t i (f 14) u R1 N1 H1 S1 Q1 s v a d OP)) as TS.
 pose proof (ArithmeticFixedForwardModelLift.step_fact G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) R1 N1 H1 S1 Q1 (f 13) u v HM MC MQ (ArithmeticForwardTransitionSyntax.target_step G (common (f 0) (f 1) (f 2)) (f 13) t i (f 14) u R1 N1 H1 S1 Q1 s v a d OP)) as US.
 pose proof (advance_entry G f p t s HC PP TS (source_entry G f i t u p j HS)) as SN.
 pose proof (advance_entry G f p u v HC PP US (target_entry G f i t u p j HS)) as UN.
 pose proof (ArithmeticForwardWorkEnvelope.transition G (raw (f 0) (f 1)) (f 2) p (common (f 0) (f 1) (f 2)) (f 13) t i (f 14) j u R1 N1 H1 S1 Q1 s v a d
 (entry_raw G f p u (elapsed_bound G f i t u p j HS) (target_entry G f i t u p j HS)) (work_bound G f i t u p j HS) HT) as WORK.
 pose proof (entry_scope G f (Succ p) s SN) as SC.
 pose proof (entry_field G f (Succ p) s PP SN) as BS.
 pose proof (context_field G f HC) as BN.
 pose proof (ArithmeticFixedForwardModelLift.recover_standard G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) R1 N1 H1 S1 (f 13) s a (f 14) HM MC SC
 (ArithmeticForwardState.normal_path G (step (f 0) (f 1) (f 2)) R1 N1 H1 S1 (f 13) s a (f 14) d v NEXT) BN BS (count_field G f a PA)) as NC.
 pose proof (ArithmeticFixedForwardModelLift.recover_standard G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) R1 N1 H1 S1 (f 13) s d v HM MC SC
 (ArithmeticForwardState.other_path G (step (f 0) (f 1) (f 2)) R1 N1 H1 S1 (f 13) s a (f 14) d v NEXT) BN BS (work_field G f (Succ p) d PP WORK)) as NV.
 apply and_intro;[|apply and_intro;assumption].
 unfold state;apply and_intro;[exact SN|apply and_intro;[exact UN|]].
 apply and_intro;[exact CI|apply and_intro;[exact WORK|]].
 unfold ArithmeticForwardState.state;apply and_intro;[exact (ArithmeticFixedForwardModels.main G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) HM)|].
 apply and_intro;[eapply and_left;exact NV|apply and_intro;[eapply and_right;exact NC|]].
 apply and_intro;[eapply and_right;exact NV|].
 exact (ArithmeticForwardState.normal_target G (common (f 0) (f 1) (f 2)) (f 3) (f 4) (f 5) (f 6) (f 13) t i (f 14) j u (forward G f i t u p j HS)).
Defined.
End ArithmeticFixedForwardAdvance.
Print Assumptions ArithmeticFixedForwardAdvance.advance.
