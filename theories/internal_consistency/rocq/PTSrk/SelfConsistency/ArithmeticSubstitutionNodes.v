(** Bounded EA induction constructs an output node count <= source count times replacement count for every ORIGINAL Substitute fact, at every cutoff. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionNodeSteps.
Module ArithmeticSubstitutionNodes.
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
Import ArithmeticSubstitutionNodeSteps.ArithmeticSubstitutionNodeSteps ArithmeticSubstitutionNodeLeaves.ArithmeticSubstitutionNodeLeaves.
Definition point_step G W T V H K t k a u s b
 (MT:derives G (model W T (Succ W))) (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HQ:derives G (capacity W V K)) (HP:derives G (before (property W T V H K) t))
 (HT:derives G (count V H t s)) (HA:derives G (count V H a b))
 (HF:derives G (fact T (Succ W) Substitute [k;a;t;u])) (HK:derives G (Le (Mul s b) K)) :
 derives G (result V H s b u).
Proof.
 eapply checker;[|exact MT|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [subst_sort;subst_below;subst_selected;subst_above;clause PiNode;clause LamNode;clause AppNode]
 G W T (Succ W) (invoke Substitute [k;a;t;u]) (result V H s b u)).
 split;[exact (copied_branch G subst_sort W T V H t k a u s b [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] eq_refl eq_refl MN HT HA)|].
 split;[exact (copied_branch G subst_below W T V H t k a u s b [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 2)] eq_refl eq_refl MN HT HA)|].
 split;[eapply selected_branch;eassumption|].
 split;[eapply above_branch;eassumption|].
 split;[eapply node_branch;eassumption|].
 split;[eapply node_branch;eassumption|].
 split;[eapply node_branch;eassumption|exact tt].
Defined.
Definition at_step G W T V H K t
 (MT:derives G (model W T (Succ W))) (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HQ:derives G (capacity W V K)) (HP:derives G (before (property W T V H K) t)) :
 derives G (at_code W T V H K t).
Proof.
 pose proof (push 5 (Add W V) G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT;cbn [rename_term] in PMT.
 pose proof (push 5 (Add W V) G _ MN) as PMN;unfold raise in PMN;rewrite ArithmeticTermNodesProgram.model_rename in PMN.
 pose proof (push 5 (Add W V) G _ HQ) as PHQ;unfold raise in PHQ;rewrite capacity_rename in PHQ.
 pose proof (push 5 (Add W V) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 4 apply imp_intro.
 eapply point_step;[relax PMT|relax PMN|relax PHQ|relax PHP|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Defined.
Definition all_bounded G W T V H K
 (MT:derives G (model W T (Succ W))) (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HQ:derives G (capacity W V K)) : derives G (All (property W T V H K)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite model_rename in PMT;cbn [rename_term] in PMT.
 pose proof (renaming _ _ Datatypes.S MN) as PMN;rewrite ArithmeticTermNodesProgram.model_rename in PMN.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite capacity_rename in PHQ.
 apply all_intro,imp_intro;eapply at_step;[relax PMT|relax PMN|relax PHQ|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T V H K)) end;apply here.
Defined.
Definition bounded G W T V H K t k a u s b
 (MT:derives G (model W T (Succ W))) (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HQ:derives G (capacity W V K))
 (HT:derives G (count V H t s)) (HA:derives G (count V H a b))
 (HF:derives G (fact T (Succ W) Substitute [k;a;t;u])) (HK:derives G (Le (Mul s b) K)) :
 derives G (result V H s b u).
Proof.
 pose proof (all_elim G _ t (all_bounded G W T V H K MT MN HQ)) as D;rewrite property_inst in D.
 exact (use_at G W T V H K t k a u s b D HT HA HF HK).
Defined.
Definition bound G W T V H t k a u s b
 (MT:derives G (model W T (Succ W))) (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HQ:derives G (capacity W V (Mul s b)))
 (HT:derives G (count V H t s)) (HA:derives G (count V H a b))
 (HF:derives G (fact T (Succ W) Substitute [k;a;t;u])) : derives G (result V H s b u).
Proof. eapply bounded;[exact MT|exact MN|exact HQ|exact HT|exact HA|exact HF|apply reflexive]. Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 5
 (Imp (model (Var 4) (Var 3) (Succ (Var 4)))
 (Imp (ArithmeticTermNodesProgram.model (Var 2) (Var 1))
 (Imp (capacity (Var 4) (Var 2) (Var 0)) (All (property (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 5 apply all_intro;do 3 apply imp_intro;apply all_bounded;[apply under,under,here|apply under,here|apply here]. Defined.

End ArithmeticSubstitutionNodes.
Print Assumptions ArithmeticSubstitutionNodes.bound.
Print Assumptions ArithmeticSubstitutionNodes.universal.
