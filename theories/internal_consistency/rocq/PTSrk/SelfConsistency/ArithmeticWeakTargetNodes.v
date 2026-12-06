(** Bounded EA induction on the source term proves the quadratic count bound for each actual original weak head step. It includes function-position propagation. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetNodeSteps.
Module ArithmeticWeakTargetNodes.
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
Import ArithmeticWeakTargetNodeSteps.ArithmeticWeakTargetNodeSteps.
Definition point_step G W R V T C H K t n d u s
 (MR:derives G (model W R (Succ W)))
 (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ W) T (Succ V)))
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K)) (HP:derives G (before (property W R V T C H K) t))
 (HT:derives G (count C H t s)) (HF:derives G (weak V T n t d u)) (HK:derives G (Le (square s) K)) :
 derives G (result C H s u).
Proof.
 eapply ArithmeticNormalizedFacts.cases;[|exact MN|exact HF].
 split;[eapply beta_branch;eassumption|].
 split;[eapply function_branch;eassumption|exact tt].
Defined.
Definition at_step G W R V T C H K t
 (MR:derives G (model W R (Succ W)))
 (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ W) T (Succ V)))
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K)) (HP:derives G (before (property W R V T C H K) t)) : derives G (at_code W R V T C H K t).
Proof.
 pose proof (push 4 (Add V C) G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (push 4 (Add V C) G _ MN) as PMN;unfold raise in PMN;rewrite ArithmeticNormalizedFacts.model_rename in PMN;cbn [rename_term] in PMN.
 pose proof (push 4 (Add V C) G _ MH) as PMH;unfold raise in PMH;rewrite ArithmeticTermNodesProgram.model_rename in PMH.
 pose proof (push 4 (Add V C) G _ HQ) as PHQ;unfold raise in PHQ;rewrite capacity_rename in PHQ.
 pose proof (push 4 (Add V C) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro.
 eapply point_step;[relax PMR|relax PMN|relax PMH|relax PHQ|relax PHP|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_bounded G W R V T C H K
 (MR:derives G (model W R (Succ W)))
 (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ W) T (Succ V)))
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K)) : derives G (All (property W R V T C H K)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S MN) as PMN;rewrite ArithmeticNormalizedFacts.model_rename in PMN;cbn [rename_term] in PMN.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite ArithmeticTermNodesProgram.model_rename in PMH.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite capacity_rename in PHQ.
 apply all_intro,imp_intro;eapply at_step;[relax PMR|relax PMN|relax PMH|relax PHQ|].
 match goal with |-derives ?L _=>refine (eq_rect _ (fun A=>derives L A) _ _ (past_property W R V T C H K)) end;apply here.
Defined.
Definition bounded G W R V T C H K t n d u s
 (MR:derives G (model W R (Succ W)))
 (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ W) T (Succ V)))
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K))
 (HT:derives G (count C H t s)) (HF:derives G (weak V T n t d u)) (HK:derives G (Le (square s) K)) :
 derives G (result C H s u).
Proof.
 pose proof (all_elim G _ t (all_bounded G W R V T C H K MR MN MH HQ)) as D;rewrite property_inst in D.
 exact (use_at G W R V T C H K t n d u s D HT HF HK).
Defined.
Definition bound G W R V T C H t n d u s
 (MR:derives G (model W R (Succ W)))
 (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ W) T (Succ V)))
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C (square s)))
 (HT:derives G (count C H t s)) (HF:derives G (weak V T n t d u)) : derives G (result C H s u).
Proof. eapply bounded;[exact MR|exact MN|exact MH|exact HQ|exact HT|exact HF|apply reflexive]. Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 7
 (Imp (model (Var 6) (Var 5) (Succ (Var 6)))
 (Imp (ArithmeticNormalizedFacts.model (Var 4) (Var 5) (Succ (Var 6)) (Var 3) (Succ (Var 4)))
 (Imp (ArithmeticTermNodesProgram.model (Var 2) (Var 1))
 (Imp (capacity (Var 6) (Var 4) (Var 2) (Var 0)) (All (property (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 7 apply all_intro;do 4 apply imp_intro;apply all_bounded;[apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.

End ArithmeticWeakTargetNodes.
Print Assumptions ArithmeticWeakTargetNodes.bound.
Print Assumptions ArithmeticWeakTargetNodes.universal.
