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
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoveryBudget ArithmeticBinaryConstructors ArithmeticHeadBranchCounts ArithmeticStandardCodeEnvelope ArithmeticScopeConstructors ArithmeticStandardConstructors ArithmeticAdditionAssociativity ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticClauseAssignments.
Module ArithmeticStandardRecoveryChildren.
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
Import ArithmeticStandardRecoveryBudget.ArithmeticStandardRecoveryBudget ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition head_count G h i k j (EJ:derives G (Eq (Add h (Add i k)) j)) : derives G (Le h j).
Proof. eapply right_equality;[exact EJ|apply extend_right]. Defined.
Definition counts G kind f n t j a p q h i k x y (HC:derives G (conditions f))
 (HS:derives G (state f n t j a p q)) (EJ:derives G (Eq (Add h (Add i k)) j))
 (HP:derives G (ArithmeticHeadPathProgram.fact (f 4) (f 5) n t h (binary (tag kind) x y))) :
 derives G (ArithmeticHeadBranchCounts.children (f 8) (f 9) (ArithmeticQuadraticEnvelope.value (f 14) (Add p h)) (f 13) a j h i k x y).
Proof.
 pose proof (head_count G h i k j EJ) as HH.
 pose proof (phase G f n t j a p q h (binary (tag kind) x y) HC HS HH HP) as PH.
 eapply ArithmeticHeadBranchCounts.construct;
 [exact (head_model G f HC)|exact (count_model G f HC)|exact HP|exact (actual_nodes G f n t j a p q HS)|eapply and_left;exact PH| | |exact EJ].
 - eapply transitive;[exact (node_bound G f n t j a p q HS)|apply ArithmeticQuadraticEnvelope.monotone;[apply reflexive|apply extend_right]].
 - eapply transitive;[apply ArithmeticQuadraticEnvelope.monotone;[apply reflexive|exact (head_work G f n t j a p q h HS HH)]|exact (node_ceiling G f HC)].
Defined.
Definition child_state G f n t j a p q h i x r m
 (HS:derives G (state f n t j a p q))
 (HI:derives G (Le (Add h i) j)) (HM:derives G (Le m (Succ n)))
 (HR:derives G (ArithmeticStandardBranchReserve.reserve (f 13) a j h i r))
 (BR:derives G (Le r (ArithmeticQuadraticEnvelope.value (f 14) (Add p h))))
 (FR:derives G (ArithmeticTermNodesProgram.fact (f 8) (f 9) x r))
 (HE:derives G (ArithmeticUniformNormalCodeStep.entry (f 0) (f 1) (context f) (f 13) (f 15) (Succ (Add q h)) m x)) :
 derives G (state f m x i r (Add p h) (Succ (Add q h))).
Proof.
 apply and_intro;[exact FR|apply and_intro;[exact BR|apply and_intro;[exact HE|apply and_intro]]].
 - eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
   eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact HI|exact (work_bound G f n t j a p q HS)].
 - apply and_intro.
   + eapply ArithmeticStandardBranchPotential.advance_clock;
     [exact (time_bound G f n t j a p q HS)|apply ArithmeticStandardBranchReserve.charge;exact HR].
   + eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact HM|].
     eapply ArithmeticStandardBranchPotential.child_headroom;
     [exact (context_bound G f n t j a p q HS)|apply ArithmeticStandardBranchReserve.charge;exact HR].
Defined.
Definition joined_entry G kind f n t j a p q h i k x y c d r s
 (HC:derives G (conditions f)) (HS:derives G (state f n t j a p q))
 (RL:derives G (ArithmeticStandardBranchReserve.reserve (f 13) a j h i r))
 (RR:derives G (ArithmeticStandardBranchReserve.reserve (f 13) a j h k s))
 (OL:derives G (output f c n x i r (Succ (Add q h))))
 (OR:derives G (output f d (next kind n) y k s (Succ (Add q h)))) :
 derives G (ArithmeticUniformNormalCodeStep.entry (f 0) (f 1) (context f) (f 13) (f 15) (clock f q j a) n (binary (tag kind) c d)).
Proof.
 assert (ENV:derives G (ArithmeticPairEnvelope.envelope
 (ArithmeticUniformNormalCodeStep.value (context f) (f 13) (f 15) (clock f q j a)) (binary (tag kind) c d))).
 { eapply ArithmeticStandardCodeEnvelope.node_before;
 [exact (ceiling_positive G f n t j a p q HC HS)|exact (exponent_floor G f HC)| | |eapply and_right;eapply and_left;exact OL|eapply and_right;eapply and_left;exact OR].
 - eapply ArithmeticStandardBranchReserve.clock_reserve;[apply reflexive|exact RL].
 - eapply ArithmeticStandardBranchReserve.clock_reserve;[apply reflexive|exact RR]. }
 apply and_intro;[|exact ENV].
 eapply ArithmeticScopeConstructors.node;
 [exact (original_model G f HC)|do 2 eapply and_left;exact OL|do 2 eapply and_left;exact OR|].
 eapply transitive;[|exact (scope_capacity G f HC)].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;
 [eapply transitive;[apply extend_right|exact (context_room G f n t j a p q HS)]|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[|apply reflexive].
 eapply transitive;[apply extend_right|].
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticAffineIterationEnvelope.monotone;exact (time_bound G f n t j a p q HS)|exact ENV].
Defined.
Definition join G kind f n t j a p q h i k x y c d r s
 (HC:derives G (conditions f)) (HS:derives G (state f n t j a p q))
 (EJ:derives G (Eq (Add h (Add i k)) j))
 (HP:derives G (ArithmeticHeadPathProgram.fact (f 4) (f 5) n t h (binary (tag kind) x y)))
 (RL:derives G (ArithmeticStandardBranchReserve.reserve (f 13) a j h i r))
 (RR:derives G (ArithmeticStandardBranchReserve.reserve (f 13) a j h k s))
 (OL:derives G (output f c n x i r (Succ (Add q h))))
 (OR:derives G (output f d (next kind n) y k s (Succ (Add q h)))) :
 derives G (output f (binary (tag kind) c d) n t j a q).
Proof.
 pose proof (joined_entry G kind f n t j a p q h i k x y c d r s HC HS RL RR OL OR) as HE.
 apply and_intro;[exact HE|].
 eapply ArithmeticStandardBounds.transport;
 [apply eq_reflexivity|apply eq_reflexivity|exact EJ|apply eq_reflexivity|].
 eapply (ArithmeticStandardConstructors.binary_intro G (f 22) (f 21) (Succ (f 18)) (f 23) kind
 (match kind with PiNode=>2|LamNode=>3|AppNode=>4 end) n t h i k x y c d);
 [destruct kind;reflexivity|exact (destination_standard G f HC)|eapply and_right;exact OL|eapply and_right;exact OR| |].
 - exact (recover_head G f n t j a p q h (binary (tag kind) x y) HC HS (head_count G h i k j EJ) HP).
 - eapply ArithmeticStandardBounds.head_bound;
   [exact (standard_capacity G f HC)|exact (context_raw G f n t j a p q HS)|exact (source_raw G f n t j a p q HS)| |].
   + eapply left_equality;[apply symmetry;exact EJ|exact (work_raw G f n t j a p q j HS (reflexive G j))].
   + eapply code_raw;[exact (time_bound G f n t j a p q HS)|eapply and_right;exact HE].
Defined.
End ArithmeticStandardRecoveryChildren.
Print Assumptions ArithmeticStandardRecoveryChildren.counts.
Print Assumptions ArithmeticStandardRecoveryChildren.child_state.
Print Assumptions ArithmeticStandardRecoveryChildren.join.
