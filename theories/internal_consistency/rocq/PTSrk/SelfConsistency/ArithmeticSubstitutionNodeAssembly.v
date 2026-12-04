(** Both annotated binder fields reuse the existing counted-node constructor. The shifted argument has the same exact count; output counts are existential witnesses. *)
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
Module ArithmeticSubstitutionNodeAssembly.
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
Definition node_values G W T V H K q t a a' b k x y u v s i j
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HP:derives G (before (property W T V H K) t))
 (HQ:derives G (capacity W V K))
 (HA:derives G (count V H a b)) (HA':derives G (count V H a' b))
 (DX:derives G (Le (Succ x) t)) (DY:derives G (Le (Succ y) t))
 (FX:derives G (fact T (Succ W) Substitute [k;a;x;u]))
 (FY:derives G (fact T (Succ W) Substitute [next q k;a';y;v]))
 (BO:derives G (Le (binary (tag q) u v) W))
 (HK:derives G (Le (Mul s b) K))
 (IP:derives G (ArithmeticTermNodesViews.point V H s x y i j)) :
 derives G (result V H s b (binary (tag q) u v)).
Proof.
 pose proof (and_left _ _ _ IP) as ES.
 assert (KI:derives G (Le (Mul (Succ (Add i j)) b) K)).
 { eapply left_equality;[apply multiplication_left;exact ES|exact HK]. }
 eapply result_count;[apply symmetry;exact ES|].
 eapply ArithmeticReplacementNodeAssembly.node.
 - exact MN.
 - exact (ArithmeticTermNodesPositive.positive G V H a b MN HA).
 - eapply output_head;[exact HQ|exact BO|exact KI].
 - eapply prior;[exact HP|exact DX|eapply and_left;eapply and_right;exact IP|exact HA|exact FX|].
   eapply child_guard;[apply successor_right,extend_right|exact KI].
 - eapply prior;[exact HP|exact DY|eapply and_right;eapply and_right;exact IP|exact HA'|exact FY|].
   eapply child_guard;[apply successor_right,extend_left|exact KI].
Defined.
Definition node_result G W T V H K q t a a' b k x y u v s
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HP:derives G (before (property W T V H K) t))
 (HQ:derives G (capacity W V K))
 (HA:derives G (count V H a b)) (HA':derives G (count V H a' b))
 (DX:derives G (Le (Succ x) t)) (DY:derives G (Le (Succ y) t))
 (FX:derives G (fact T (Succ W) Substitute [k;a;x;u]))
 (FY:derives G (fact T (Succ W) Substitute [next q k;a';y;v]))
 (BO:derives G (Le (binary (tag q) u v) W))
 (HK:derives G (Le (Mul s b) K))
 (HT:derives G (count V H (binary (tag q) x y) s)) :
 derives G (result V H s b (binary (tag q) u v)).
Proof.
 pose proof (ArithmeticTermNodesViews.node_view G q V H x y s MN HT) as HV.
 pose proof (push 2 V G _ MN) as PMN;unfold raise in PMN;rewrite ArithmeticTermNodesProgram.model_rename in PMN.
 pose proof (push 2 V G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 2 V G _ HQ) as PHQ;unfold raise in PHQ;rewrite capacity_rename in PHQ.
 pose proof (push 2 V G _ HA) as PHA;unfold raise in PHA;unfold count in PHA;rewrite ArithmeticTermNodesProgram.fact_rename in PHA.
 pose proof (push 2 V G _ HA') as PHA';unfold raise in PHA';unfold count in PHA';rewrite ArithmeticTermNodesProgram.fact_rename in PHA'.
 pose proof (push 2 V G _ DX) as PDX;unfold raise in PDX;cbn [rename_formula rename_term] in PDX;rewrite ?binary_rename in PDX.
 pose proof (push 2 V G _ DY) as PDY;unfold raise in PDY;cbn [rename_formula rename_term] in PDY;rewrite ?binary_rename in PDY.
 pose proof (push 2 V G _ FX) as PFX;unfold raise in PFX;rewrite fact_rename in PFX;cbn [map rename_term] in PFX;rewrite ?next_rename in PFX.
 pose proof (push 2 V G _ FY) as PFY;unfold raise in PFY;rewrite fact_rename in PFY;cbn [map rename_term] in PFY;rewrite ?next_rename in PFY.
 pose proof (push 2 V G _ BO) as PBO;unfold raise in PBO;cbn [rename_formula rename_term] in PBO;rewrite ?binary_rename in PBO.
 pose proof (push 2 V G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK;rewrite ?binary_rename in PHK.
 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite result_rename,binary_rename.
 eapply node_values;[relax PMN|relax PHP|relax PHQ|relax PHA|relax PHA'|relax PDX|relax PDY|relax PFX|relax PFY|relax PBO|relax PHK|apply here].
Defined.

End ArithmeticSubstitutionNodeAssembly.
