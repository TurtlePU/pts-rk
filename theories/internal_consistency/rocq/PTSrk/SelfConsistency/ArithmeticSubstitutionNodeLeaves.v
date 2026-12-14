(** Literal sort and variable substitution clauses construct counted outputs, without an output-count premise. *)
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
Module ArithmeticSubstitutionNodeLeaves.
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
Definition copy G V H t u s b
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HC:derives G (count V H t s)) (HA:derives G (count V H u b)) :
 derives G (result V H s b t).
Proof.
 eapply ArithmeticBoundedTermNodes.introduce;[|exact HC].
 apply ArithmeticReadbackMassDegree.factor_right.
 exact (ArithmeticTermNodesPositive.positive G V H u b MN HA).
Defined.
Definition selected G V H t a s b
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HC:derives G (count V H t s)) (HA:derives G (count V H a b)) :
 derives G (result V H s b a).
Proof.
 eapply ArithmeticBoundedTermNodes.introduce;[|exact HA].
 apply ArithmeticDigitBounds.product_lower.
 exact (ArithmeticTermNodesPositive.positive G V H t s MN HC).
Defined.
Definition copied_branch G c W T V H t k a u s b args
 (EH:head c=invoke Substitute args) (EQ:nth 2 args Zero=nth 3 args Zero)
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HC:derives G (count V H t s)) (HA:derives G (count V H a b)) :
 branch c G W T (Succ W) (invoke Substitute [k;a;t;u]) (result V H s b u).
Proof.
 pose proof (copy G V H t a s b MN HC HA) as HR.
 pose proof (push (local_count c) W G _ HR) as PR;unfold raise in PR;rewrite result_rename in PR.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?C _=>pose proof (copied C c T (Succ W) Substitute args [k;a;t;u] 2 3 EH EQ (here _ _)) as E end.
 cbn [nth] in E;eapply result_output;[exact E|relax PR].
Defined.
Definition selected_branch G W T V H t k a u s b
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HC:derives G (count V H t s)) (HA:derives G (count V H a b)) :
 branch subst_selected G W T (Succ W) (invoke Substitute [k;a;t;u]) (result V H s b u).
Proof.
 pose proof (selected G V H t a s b MN HC HA) as HR.
 pose proof (push 3 W G _ HR) as PR;unfold raise in PR;rewrite result_rename in PR.
 unfold branch;change (derives (matrix subst_selected T (Succ W) (invoke Substitute [k;a;t;u])::context 3 W G) (raise 3 (result V H s b u))).
 unfold raise;rewrite result_rename.
 match goal with |-derives ?C _=>pose proof (copied C subst_selected T (Succ W) Substitute
 [Var 0;Var 1;unary TVar (Var 2);Var 1] [k;a;t;u] 1 3 eq_refl eq_refl (here _ _)) as E end.
 cbn [nth] in E;eapply result_output;[exact E|relax PR].
Defined.
Definition above G W V H K n s b
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HQ:derives G (capacity W V K)) (HN:derives G (Le (unary TVar n) W))
 (HS:derives G (Le (Succ Zero) s)) (HB:derives G (Le (Succ Zero) b))
 (HK:derives G (Le (Mul s b) K)) : derives G (result V H s b (unary TVar n)).
Proof.
 eapply (ArithmeticBoundedTermNodes.leaf G V H (Mul s b) true n);[exact MN|apply ArithmeticReadbackMassDegree.product_positive;assumption|].
 eapply transitive;[apply query_monotone;[exact HN|]|exact HQ].
 eapply transitive with (t:=Mul s b);[apply ArithmeticReadbackMassDegree.product_positive;assumption|exact HK].
Defined.
Definition above_branch G W T V H K t k a u s b
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HQ:derives G (capacity W V K))
 (HT:derives G (count V H t s)) (HA:derives G (count V H a b))
 (HF:derives G (fact T (Succ W) Substitute [k;a;t;u])) (HK:derives G (Le (Mul s b) K)) :
 branch subst_above G W T (Succ W) (invoke Substitute [k;a;t;u]) (result V H s b u).
Proof.
 pose proof (ArithmeticTermNodesPositive.positive G V H t s MN HT) as BS.
 pose proof (ArithmeticTermNodesPositive.positive G V H a b MN HA) as BB.
 pose proof (reflects G _ _ (field_bound G T (Succ W) Substitute [k;a;t;u] 3 HF)) as BO.
 pose proof (push 5 W G _ MN) as PMN;unfold raise in PMN;rewrite ArithmeticTermNodesProgram.model_rename in PMN.
 pose proof (push 5 W G _ HQ) as PHQ;unfold raise in PHQ;rewrite capacity_rename in PHQ.
 pose proof (push 5 W G _ BS) as PBS;unfold raise in PBS;cbn [rename_formula rename_term] in PBS;rewrite ?binary_rename in PBS.
 pose proof (push 5 W G _ BB) as PBB;unfold raise in PBB;cbn [rename_formula rename_term] in PBB;rewrite ?binary_rename in PBB.
 pose proof (push 5 W G _ BO) as PBO;unfold raise in PBO;cbn [rename_formula rename_term] in PBO;rewrite ?binary_rename in PBO.
 pose proof (push 5 W G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK;rewrite ?binary_rename in PHK.
 unfold branch;change (derives (matrix subst_above T (Succ W) (invoke Substitute [k;a;t;u])::context 5 W G) (raise 5 (result V H s b u))).
 unfold raise;rewrite result_rename.
 match goal with |-derives ?C _=>pose proof (argument C subst_above T (Succ W) Substitute
 [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 3)] [k;a;t;u] 3 eq_refl (here _ _)) as EO end.
 cbn [nth local_count] in EO.
 eapply result_output;[exact EO|].
 eapply above;[relax PMN|relax PHQ|eapply left_equality;[apply symmetry;exact EO|relax PBO]|relax PBS|relax PBB|relax PHK].
Defined.

End ArithmeticSubstitutionNodeLeaves.
