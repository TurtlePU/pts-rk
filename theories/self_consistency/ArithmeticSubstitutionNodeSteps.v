(** Original binder links preserve the exact replacement count by Shift preservation. Both recursive child counts stay in one fixed finite graph. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticShiftNodes.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedTermNodes ArithmeticTermNodesPositive ArithmeticProductComparison ArithmeticReplacementNodeAssembly.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionNodesSyntax ArithmeticReadbackMassDegree.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionBinaryConstructors ArithmeticSubstitutionNodeAssembly ArithmeticSubstitutionNodeLeaves.
Module ArithmeticSubstitutionNodeSteps.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftNodesSyntax.ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticSubstitutionNodesSyntax.ArithmeticSubstitutionNodesSyntax.
Import ArithmeticSubstitutionBinaryConstructors.ArithmeticSubstitutionBinaryConstructors.
Definition link_count G q W T V H K a a' b
 (MT:derives G (model W T (Succ W))) (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HQ:derives G (capacity W V K)) (HB:derives G (Le b K))
 (HA:derives G (count V H a b)) (HL:derives G (link q T (Succ W) a a')) :
 derives G (count V H a' b).
Proof.
 destruct q;cbn [link] in HL.
 - eapply ArithmeticShiftNodes.bounded_preserve;[exact MT|exact MN|exact HA|exact HL|exact HB|exact HQ].
 - eapply ArithmeticShiftNodes.bounded_preserve;[exact MT|exact MN|exact HA|exact HL|exact HB|exact HQ].
 - eapply ArithmeticTermNodesBounds.transport;[exact HL|apply eq_reflexivity|exact HA].
Defined.
Definition node_branch G q W T V H K t k a u s b
 (MT:derives G (model W T (Succ W))) (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HQ:derives G (capacity W V K)) (HP:derives G (before (property W T V H K) t))
 (HT:derives G (count V H t s)) (HA:derives G (count V H a b))
 (HF:derives G (fact T (Succ W) Substitute [k;a;t;u])) (HK:derives G (Le (Mul s b) K)) :
 branch (clause q) G W T (Succ W) (invoke Substitute [k;a;t;u]) (result V H s b u).
Proof.
 assert (BB:derives G (Le b K)).
 { eapply transitive;[apply ArithmeticDigitBounds.product_lower;exact (ArithmeticTermNodesPositive.positive G V H t s MN HT)|exact HK]. }
 pose proof (reflects G _ _ (field_bound G T (Succ W) Substitute [k;a;t;u] 3 HF)) as BO.
 pose proof (push (local_count (clause q)) W G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT;cbn [rename_term] in PMT.
 pose proof (push (local_count (clause q)) W G _ MN) as PMN;unfold raise in PMN;rewrite ArithmeticTermNodesProgram.model_rename in PMN.
 pose proof (push (local_count (clause q)) W G _ HQ) as PHQ;unfold raise in PHQ;rewrite capacity_rename in PHQ.
 pose proof (push (local_count (clause q)) W G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push (local_count (clause q)) W G _ HT) as PHT;unfold raise in PHT;unfold count in PHT;rewrite ArithmeticTermNodesProgram.fact_rename in PHT.
 pose proof (push (local_count (clause q)) W G _ HA) as PHA;unfold raise in PHA;unfold count in PHA;rewrite ArithmeticTermNodesProgram.fact_rename in PHA.
 pose proof (push (local_count (clause q)) W G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 pose proof (push (local_count (clause q)) W G _ BB) as PBB;unfold raise in PBB;cbn [rename_formula rename_term] in PBB.
 pose proof (push (local_count (clause q)) W G _ BO) as PBO;unfold raise in PBO;cbn [rename_formula rename_term] in PBO.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (clause q) T (Succ W) Substitute [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;a;t;u] 1 (head_exact q) (here _ _)) as EA;
 pose proof (argument C (clause q) T (Succ W) Substitute [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;a;t;u] 2 (head_exact q) (here _ _)) as EI;
 pose proof (argument C (clause q) T (Succ W) Substitute [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;a;t;u] 3 (head_exact q) (here _ _)) as EO;
 pose proof (first_premise C q T (Succ W) (invoke Substitute [k;a;t;u]) (here _ _)) as FX;
 pose proof (second_premise C q T (Succ W) (invoke Substitute [k;a;t;u]) (here _ _)) as FY;
 pose proof (link_premise C q T (Succ W) (invoke Substitute [k;a;t;u]) (here _ _)) as FL end.
 cbn [nth] in EA,EI,EO.
 set (d:=local_count (clause q)) in *.
 match goal with |-derives ?C _=>
 assert (CA:derives C (count (up d V) (up d H) (Var 1) (up d b))) by
 (eapply ArithmeticTermNodesBounds.transport;[apply symmetry;exact EA|apply eq_reflexivity|relax PHA]);
 assert (CB:derives C (count (up d V) (up d H) (replacement q) (up d b))) by
 (eapply link_count;[relax PMT|relax PMN|relax PHQ|relax PBB|exact CA|exact FL]) end.
 eapply result_output;[exact EO|].
 eapply ArithmeticSubstitutionNodeAssembly.node_result;
 [relax PMN|relax PHP|relax PHQ|exact CA|exact CB| | |exact FX|exact FY| |relax PHK|].
 - eapply right_equality;[exact EI|apply first_bound].
 - eapply right_equality;[exact EI|apply second_bound].
 - eapply left_equality;[apply symmetry;exact EO|relax PBO].
 - eapply ArithmeticTermNodesBounds.transport;[apply symmetry;exact EI|apply eq_reflexivity|relax PHT].
Defined.

End ArithmeticSubstitutionNodeSteps.
