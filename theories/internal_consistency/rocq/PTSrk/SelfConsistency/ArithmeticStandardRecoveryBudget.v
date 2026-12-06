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
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoveryConditions ArithmeticTermNodesPositive ArithmeticOffsetHeadEnvelope ArithmeticOffsetHistoryEnvelope ArithmeticBoundedTermNodes ArithmeticAdditionOrder ArithmeticMultiplicationLaws ArithmeticProductComparison ArithmeticExponentLaws ArithmeticCallEnvelope ArithmeticAffineIterationEnvelope ArithmeticStructuralCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticPairEnvelope ArithmeticSuccessorDeductions.
Module ArithmeticStandardRecoveryBudget.
Import ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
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
Import ArithmeticStandardRecoveryConditions.ArithmeticStandardRecoveryConditions.
Definition actual_nodes G f n t j a p q (HS:derives G (state f n t j a p q)) : derives G (ArithmeticTermNodesProgram.fact (f 8) (f 9) t a).
Proof. eapply and_left;exact HS. Defined.
Definition node_bound G f n t j a p q (HS:derives G (state f n t j a p q)) : derives G (Le a (ArithmeticQuadraticEnvelope.value (f 14) p)).
Proof. eapply and_left;do 1 eapply and_right;exact HS. Defined.
Definition source_entry G f n t j a p q (HS:derives G (state f n t j a p q)) : derives G (ArithmeticUniformNormalCodeStep.entry (f 0) (f 1) (context f) (f 13) (f 15) q n t).
Proof. eapply and_left;do 2 eapply and_right;exact HS. Defined.
Definition work_bound G f n t j a p q (HS:derives G (state f n t j a p q)) : derives G (Le (Add p j) (f 16)).
Proof. eapply and_left;do 3 eapply and_right;exact HS. Defined.
Definition time_bound G f n t j a p q (HS:derives G (state f n t j a p q)) : derives G (Le (clock f q j a) (f 17)).
Proof. eapply and_left;do 4 eapply and_right;exact HS. Defined.
Definition context_bound G f n t j a p q (HS:derives G (state f n t j a p q)) : derives G (Le (Add n (ArithmeticStandardBranchPotential.potential (f 13) j a)) (f 12)).
Proof. do 5 eapply and_right;exact HS. Defined.
Definition source_scope G f n t j a p q (HS:derives G (state f n t j a p q)) :
 derives G (fact (f 1) (Succ (f 0)) Scope [n;t]).
Proof. eapply and_left;exact (source_entry G f n t j a p q HS). Defined.
Definition context_room G f n t j a p q (HS:derives G (state f n t j a p q)) :
 derives G (Le (Add n (f 13)) (context f)).
Proof. apply ArithmeticAdditionOrder.left_monotone;eapply transitive;[apply extend_right|exact (context_bound G f n t j a p q HS)]. Defined.
Definition count_positive G f n t j a p q (HC:derives G (conditions f)) (HS:derives G (state f n t j a p q)) :
 derives G (Le (Succ Zero) a).
Proof. eapply ArithmeticTermNodesPositive.positive;[exact (count_model G f HC)|exact (actual_nodes G f n t j a p q HS)]. Defined.
Definition count_ceiling G f n t j a p q (HC:derives G (conditions f)) (HS:derives G (state f n t j a p q)) :
 derives G (Le a (f 13)).
Proof. eapply transitive;[exact (node_bound G f n t j a p q HS)|].
 eapply transitive;[apply ArithmeticQuadraticEnvelope.monotone;[apply reflexive|eapply transitive;[apply extend_right|exact (work_bound G f n t j a p q HS)]]|exact (node_ceiling G f HC)]. Defined.
Definition ceiling_positive G f n t j a p q (HC:derives G (conditions f)) (HS:derives G (state f n t j a p q)) :
 derives G (Le (Succ Zero) (f 13)).
Proof. eapply transitive;[exact (count_positive G f n t j a p q HC HS)|exact (count_ceiling G f n t j a p q HC HS)]. Defined.
Definition head_charge G S j a h (HH:derives G (Le h j)) (HA:derives G (Le (Succ Zero) a)) :
 derives G (Le (Succ h) (ArithmeticStandardBranchPotential.potential S j a)).
Proof.
 eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
 apply ArithmeticAdditionOrder.monotone;[|exact HA].
 eapply transitive;[exact HH|].
 eapply right_equality;[apply ArithmeticMultiplicationLaws.commutative|].
 apply product_lower,successor_monotone,ArithmeticOrderDeductions.zero.
Defined.
Definition head_work G f n t j a p q h (HS:derives G (state f n t j a p q)) (HH:derives G (Le h j)) :
 derives G (Le (Add p h) (f 16)).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact HH|exact (work_bound G f n t j a p q HS)]. Defined.
Definition head_time G f n t j a p q h (HC:derives G (conditions f)) (HS:derives G (state f n t j a p q)) (HH:derives G (Le h j)) :
 derives G (Le (Succ (Add q h)) (clock f q j a)).
Proof. eapply left_equality;[apply arithmetic,addition_successor|].
 apply ArithmeticAdditionOrder.right_monotone;apply head_charge;[exact HH|exact (count_positive G f n t j a p q HC HS)]. Defined.
Definition phase G f n t j a p q h u (HC:derives G (conditions f))
 (HS:derives G (state f n t j a p q)) (HH:derives G (Le h j))
 (HP:derives G (ArithmeticHeadPathProgram.fact (f 4) (f 5) n t h u)) :
 derives G (ArithmeticOffsetHistoryEnvelope.output (f 0) (f 1) (f 8) (f 9) (context f) (f 13) (f 14) (f 15) p q h n u).
Proof.
 eapply ArithmeticOffsetHeadEnvelope.path_bound;
 [exact (node_models G f HC)|exact (code_models G f HC)|exact (head_model G f HC)|exact (history_capacity G f HC)|exact (context_room G f n t j a p q HS)|exact (node_ceiling G f HC)|exact (head_work G f n t j a p q h HS HH)| |exact HP| |exact (source_entry G f n t j a p q HS)].
 - eapply transitive;[exact (head_time G f n t j a p q h HC HS HH)|exact (time_bound G f n t j a p q HS)].
 - eapply ArithmeticBoundedTermNodes.introduce;[exact (node_bound G f n t j a p q HS)|exact (actual_nodes G f n t j a p q HS)].
Defined.
Definition context_raw G f n t j a p q (HS:derives G (state f n t j a p q)) : derives G (Le n (raw f)).
Proof. eapply transitive;[eapply transitive;[apply extend_right|exact (context_room G f n t j a p q HS)]|apply extend_right]. Defined.
Definition work_raw G f n t j a p q h (HS:derives G (state f n t j a p q)) (HH:derives G (Le h j)) : derives G (Le h (raw f)).
Proof. eapply transitive;[eapply transitive;[apply extend_left|exact (head_work G f n t j a p q h HS HH)]|eapply transitive;[apply extend_right|apply extend_left]]. Defined.
Definition code_raw G f i u (HI:derives G (Le i (f 17)))
 (HE:derives G (ArithmeticPairEnvelope.envelope (ArithmeticUniformNormalCodeStep.value (context f) (f 13) (f 15) i) u)) : derives G (Le u (raw f)).
Proof. eapply transitive;[eapply transitive;[apply extend_right|eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticAffineIterationEnvelope.monotone;exact HI|exact HE]]|eapply transitive;apply extend_left]. Defined.
Definition source_raw G f n t j a p q (HS:derives G (state f n t j a p q)) : derives G (Le t (raw f)).
Proof. eapply code_raw;[eapply transitive;[apply extend_right|exact (time_bound G f n t j a p q HS)]|eapply and_right;exact (source_entry G f n t j a p q HS)]. Defined.
Definition recover_head G f n t j a p q h u (HC:derives G (conditions f))
 (HS:derives G (state f n t j a p q)) (HH:derives G (Le h j))
 (HP:derives G (ArithmeticHeadPathProgram.fact (f 4) (f 5) n t h u)) :
 derives G (ArithmeticHeadPathProgram.fact (f 18) (f 21) n t h u).
Proof.
 eapply ArithmeticHeadRecoveryCapacity.recover;
 [exact (original_model G f HC)|exact (normalized_model G f HC)|exact (head_model G f HC)|exact (destination_original G f HC)|exact (destination_normalized G f HC)|exact (destination_head G f HC)| |exact (source_scope G f n t j a p q HS)|exact HP].
 eapply transitive;[eapply ArithmeticHeadRecoveryCapacity.tower_bound;
 [exact (context_raw G f n t j a p q HS)|exact (source_raw G f n t j a p q HS)|exact (work_raw G f n t j a p q h HS HH)]|exact (destination_capacity G f HC)].
Defined.
Definition standard_query G f n t j a p q u (HC:derives G (conditions f))
 (HS:derives G (state f n t j a p q))
 (HE:derives G (ArithmeticPairEnvelope.envelope (ArithmeticUniformNormalCodeStep.value (context f) (f 13) (f 15) (clock f q j a)) u)) :
 derives G (Le (ArithmeticStandardProgram.query n t j u) (f 22)).
Proof. eapply ArithmeticStandardBounds.head_bound;
 [exact (standard_capacity G f HC)|exact (context_raw G f n t j a p q HS)|exact (source_raw G f n t j a p q HS)|exact (work_raw G f n t j a p q j HS (reflexive G j))|eapply code_raw;[exact (time_bound G f n t j a p q HS)|exact HE]]. Defined.
End ArithmeticStandardRecoveryBudget.
Print Assumptions ArithmeticStandardRecoveryBudget.phase.
Print Assumptions ArithmeticStandardRecoveryBudget.recover_head.
Print Assumptions ArithmeticStandardRecoveryBudget.standard_query.
