(** Both literal WeakTarget clauses construct the quadratic count witness. Discarded certificate fields need no extra numeric assumptions. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionNodes ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticReadbackMassDegree.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetNodesSyntax ArithmeticMultiplicationOrder.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetNodeValues.
Module ArithmeticWeakTargetNodeSteps.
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

Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticWeakTargetNodesSyntax.ArithmeticWeakTargetNodesSyntax.
Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition beta_branch G W R V T C H K n t d u s
 (MR:derives G (model W R (Succ W))) (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K)) (HT:derives G (count C H t s)) (HK:derives G (Le (square s) K)) :
 branch target_beta G V R (Succ W) T (Succ V) (ArithmeticNormalizedProgram.query WeakTarget [n;t;d;u]) (result C H s u).
Proof.
 pose proof (push 7 V G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (push 7 V G _ MH) as PMH;unfold raise in PMH;rewrite ArithmeticTermNodesProgram.model_rename in PMH.
 pose proof (push 7 V G _ HQ) as PHQ;unfold raise in PHQ;rewrite capacity_rename in PHQ.
 pose proof (push 7 V G _ HT) as PHT;unfold raise in PHT;unfold count in PHT;rewrite ArithmeticTermNodesProgram.fact_rename in PHT.
 pose proof (push 7 V G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?L _=>
 pose proof (argument L target_beta R (Succ W) T (Succ V) (slot WeakTarget)
 [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;u] 1 eq_refl (here _ _)) as EI;
 pose proof (argument L target_beta R (Succ W) T (Succ V) (slot WeakTarget)
 [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;u] 3 eq_refl (here _ _)) as EO;
 pose proof (external_premise L target_beta R (Succ W) T (Succ V)
 (ArithmeticNormalizedProgram.query WeakTarget [n;t;d;u]) 3 Substitute [Zero;Var 3;Var 2;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as FS end.
 cbn [nth] in EI,EO.
 eapply result_output;[exact EO|].
 eapply ArithmeticWeakTargetNodeValues.beta;[relax PMR|relax PMH|relax PHQ| |exact FS|relax PHK].
 eapply ArithmeticTermNodesBounds.transport;[apply symmetry;exact EI|apply eq_reflexivity|relax PHT].
Defined.
Definition function_branch G W R V T C H K n t d u s
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K)) (HP:derives G (before (property W R V T C H K) t))
 (HT:derives G (count C H t s)) (HF:derives G (weak V T n t d u)) (HK:derives G (Le (square s) K)) :
 branch target_function G V R (Succ W) T (Succ V) (ArithmeticNormalizedProgram.query WeakTarget [n;t;d;u]) (result C H s u).
Proof.
 pose proof (reflects G _ _ (field_bound G T (Succ V) (slot WeakTarget) [n;t;d;u] 3 HF)) as BO.
 pose proof (push 5 V G _ MH) as PMH;unfold raise in PMH;rewrite ArithmeticTermNodesProgram.model_rename in PMH.
 pose proof (push 5 V G _ HQ) as PHQ;unfold raise in PHQ;rewrite capacity_rename in PHQ.
 pose proof (push 5 V G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 5 V G _ HT) as PHT;unfold raise in PHT;unfold count in PHT;rewrite ArithmeticTermNodesProgram.fact_rename in PHT.
 pose proof (push 5 V G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 pose proof (push 5 V G _ BO) as PBO;unfold raise in PBO;cbn [rename_formula rename_term] in PBO.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?L _=>
 pose proof (argument L target_function R (Succ W) T (Succ V) (slot WeakTarget)
 [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 1 eq_refl (here _ _)) as EI;
 pose proof (argument L target_function R (Succ W) T (Succ V) (slot WeakTarget)
 [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 3 eq_refl (here _ _)) as EO;
 pose proof (recursive_premise L target_function R (Succ W) T (Succ V)
 (ArithmeticNormalizedProgram.query WeakTarget [n;t;d;u]) 0 (slot WeakTarget) [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as FW end.
 cbn [nth] in EI,EO.
 eapply result_output;[exact EO|].
 eapply ArithmeticWeakTargetNodeValues.function;[relax PMH|relax PHQ|relax PHP| |exact FW| | |relax PHK].
 - eapply right_equality;[exact EI|exact (ArithmeticBinaryConstructors.first_bound _ TApp (Var 1) (Var 2))].
 - eapply ArithmeticTermNodesBounds.transport;[apply symmetry;exact EI|apply eq_reflexivity|relax PHT].
 - eapply left_equality;[apply symmetry;exact EO|relax PBO].
Defined.

End ArithmeticWeakTargetNodeSteps.
