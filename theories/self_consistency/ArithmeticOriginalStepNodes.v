(** Every actual original one-step reduction has at most quadratic node growth.
    Construct the target count by internal induction, covering beta and all
    six annotated congruences. This is an EA deduction, not native agreement. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepNodeSyntax
 ArithmeticOriginalStepProgram ArithmeticWeakTargetNodeValues
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticOriginalStepNodes.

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
Import ArithmeticOriginalStepNodeSyntax.ArithmeticOriginalStepNodeSyntax
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition left_values G q W R V T C H K n t a b u s i j
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K)) (HP:derives G (before (property W R V T C H K) t))
 (DT:derives G (Le (Succ a) t)) (HF:derives G (step V T n a u))
 (HS:derives G (Le (Succ Zero) s))
 (BO:derives G (Le (binary (tag q) u b) V)) (HK:derives G (Le (square s) K))
 (IP:derives G (ArithmeticTermNodesViews.point C H s a b i j)) :
 derives G (result C H s (binary (tag q) u b)).
Proof.
 pose proof (ArithmeticWeakTargetNodeValues.left_count G C H s a b i j IP) as BI.
 pose proof (and_left _ _ _ IP) as ES.
 assert (EX:derives G (Eq (Mul (Succ (Add i j)) s) (square s))) by (apply multiplication_left,symmetry;exact ES).
 eapply ArithmeticBoundedTermNodes.enlarge;[eapply right_equality;[exact EX|apply reflexive]|].
 eapply (ArithmeticReplacementNodeAssembly.node G C H q u b i j s).
 - exact MH.
 - exact HS.
 - eapply left_equality;[apply query_equal;[apply eq_reflexivity|apply symmetry;exact EX]|].
   eapply output_head;[exact HQ|exact BO|exact HK].
 - eapply ArithmeticBoundedTermNodes.enlarge;[apply ArithmeticMultiplicationOrder.right_monotone;exact BI|].
   eapply prior;[exact HP|exact DT|eapply and_left;eapply and_right;exact IP|exact HF|].
   eapply transitive;[apply square_monotone;exact BI|exact HK].
 - eapply ArithmeticBoundedTermNodes.introduce;[apply ArithmeticReadbackMassDegree.factor_right;exact HS|eapply and_right;eapply and_right;exact IP].
Defined.
Definition left_node G q W R V T C H K n t a b u s
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K)) (HP:derives G (before (property W R V T C H K) t))
 (DT:derives G (Le (Succ a) t)) (HF:derives G (step V T n a u))
 (HT:derives G (count C H (binary (tag q) a b) s))
 (BO:derives G (Le (binary (tag q) u b) V)) (HK:derives G (Le (square s) K)) :
 derives G (result C H s (binary (tag q) u b)).
Proof.
 pose proof (ArithmeticTermNodesPositive.positive G C H (binary (tag q) a b) s MH HT) as HS.
 pose proof (ArithmeticTermNodesViews.node_view G q C H a b s MH HT) as HV.
 pose proof (push 2 C G _ MH) as PMH;unfold raise in PMH;rewrite ArithmeticTermNodesProgram.model_rename in PMH.
 pose proof (push 2 C G _ HQ) as PHQ;unfold raise in PHQ;rewrite capacity_rename in PHQ.
 pose proof (push 2 C G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 2 C G _ DT) as PDT;unfold raise in PDT;cbn [rename_formula rename_term] in PDT.
 pose proof (push 2 C G _ HF) as PHF;unfold raise in PHF;rewrite step_rename in PHF.
 pose proof (push 2 C G _ HS) as PHS;unfold raise in PHS;cbn [rename_formula rename_term] in PHS.
 pose proof (push 2 C G _ BO) as PBO;unfold raise in PBO;cbn [rename_formula rename_term] in PBO;rewrite binary_rename in PBO.
 pose proof (push 2 C G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite result_rename,binary_rename.
 eapply left_values;[relax PMH|relax PHQ|relax PHP|relax PDT|relax PHF|relax PHS|relax PBO|relax PHK|apply here].
Defined.
Definition right_values G q W R V T C H K n t a b u s i j
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K)) (HP:derives G (before (property W R V T C H K) t))
 (DT:derives G (Le (Succ b) t)) (HF:derives G (step V T n b u))
 (HS:derives G (Le (Succ Zero) s))
 (BO:derives G (Le (binary (tag q) a u) V)) (HK:derives G (Le (square s) K))
 (IP:derives G (ArithmeticTermNodesViews.point C H s a b i j)) :
 derives G (result C H s (binary (tag q) a u)).
Proof.
 pose proof (ArithmeticWeakTargetNodeValues.right_count G C H s a b i j IP) as BI.
 pose proof (and_left _ _ _ IP) as ES.
 assert (EX:derives G (Eq (Mul (Succ (Add i j)) s) (square s))) by (apply multiplication_left,symmetry;exact ES).
 eapply ArithmeticBoundedTermNodes.enlarge;[eapply right_equality;[exact EX|apply reflexive]|].
 eapply (ArithmeticReplacementNodeAssembly.node G C H q a u i j s).
 - exact MH.
 - exact HS.
 - eapply left_equality;[apply query_equal;[apply eq_reflexivity|apply symmetry;exact EX]|].
   eapply output_head;[exact HQ|exact BO|exact HK].
 - eapply ArithmeticBoundedTermNodes.introduce;[apply ArithmeticReadbackMassDegree.factor_right;exact HS|eapply and_left;eapply and_right;exact IP].
 - eapply ArithmeticBoundedTermNodes.enlarge;[apply ArithmeticMultiplicationOrder.right_monotone;exact BI|].
   eapply prior;[exact HP|exact DT|eapply and_right;eapply and_right;exact IP|exact HF|].
   eapply transitive;[apply square_monotone;exact BI|exact HK].
Defined.
Definition right_node G q W R V T C H K n t a b u s
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K)) (HP:derives G (before (property W R V T C H K) t))
 (DT:derives G (Le (Succ b) t)) (HF:derives G (step V T n b u))
 (HT:derives G (count C H (binary (tag q) a b) s))
 (BO:derives G (Le (binary (tag q) a u) V)) (HK:derives G (Le (square s) K)) :
 derives G (result C H s (binary (tag q) a u)).
Proof.
 pose proof (ArithmeticTermNodesPositive.positive G C H (binary (tag q) a b) s MH HT) as HS.
 pose proof (ArithmeticTermNodesViews.node_view G q C H a b s MH HT) as HV.
 pose proof (push 2 C G _ MH) as PMH;unfold raise in PMH;rewrite ArithmeticTermNodesProgram.model_rename in PMH.
 pose proof (push 2 C G _ HQ) as PHQ;unfold raise in PHQ;rewrite capacity_rename in PHQ.
 pose proof (push 2 C G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 2 C G _ DT) as PDT;unfold raise in PDT;cbn [rename_formula rename_term] in PDT.
 pose proof (push 2 C G _ HF) as PHF;unfold raise in PHF;rewrite step_rename in PHF.
 pose proof (push 2 C G _ HS) as PHS;unfold raise in PHS;cbn [rename_formula rename_term] in PHS.
 pose proof (push 2 C G _ BO) as PBO;unfold raise in PBO;cbn [rename_formula rename_term] in PBO;rewrite binary_rename in PBO.
 pose proof (push 2 C G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite result_rename,binary_rename.
 eapply right_values;[relax PMH|relax PHQ|relax PHP|relax PDT|relax PHF|relax PHS|relax PBO|relax PHK|apply here].
Defined.
Definition beta_branch G W R V T C H K n t u s
 (MR:derives G (model W R (Succ W))) (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K)) (HT:derives G (count C H t s)) (HK:derives G (Le (square s) K)) :
 branch ArithmeticOriginalStepProgram.beta_rule G V R (Succ W) T (Succ V)
 (ArithmeticOriginalStepProgram.query n t u) (result C H s u).
Proof.
 pose proof (push 5 V G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (push 5 V G _ MH) as PMH;unfold raise in PMH;rewrite ArithmeticTermNodesProgram.model_rename in PMH.
 pose proof (push 5 V G _ HQ) as PHQ;unfold raise in PHQ;rewrite capacity_rename in PHQ.
 pose proof (push 5 V G _ HT) as PHT;unfold raise,count in PHT;rewrite ArithmeticTermNodesProgram.fact_rename in PHT.
 pose proof (push 5 V G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?L _=>
 pose proof (argument L ArithmeticOriginalStepProgram.beta_rule R (Succ W) T (Succ V) Context
 [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);Var 4] [n;t;u] 1 eq_refl (here _ _)) as EI;
 pose proof (argument L ArithmeticOriginalStepProgram.beta_rule R (Succ W) T (Succ V) Context
 [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);Var 4] [n;t;u] 2 eq_refl (here _ _)) as EO;
 pose proof (external_premise L ArithmeticOriginalStepProgram.beta_rule R (Succ W) T (Succ V)
 (ArithmeticOriginalStepProgram.query n t u) 0 Substitute [Zero;Var 3;Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as FS end.
 cbn [nth] in EI,EO.
 eapply result_output;[exact EO|].
 eapply ArithmeticWeakTargetNodeValues.beta;[relax PMR|relax PMH|relax PHQ| |exact FS|relax PHK].
 eapply ArithmeticTermNodesBounds.transport;[apply symmetry;exact EI|apply eq_reflexivity|relax PHT].
Defined.
Definition left_branch G q W R V T C H K n t u s
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K)) (HP:derives G (before (property W R V T C H K) t))
 (HT:derives G (count C H t s)) (HF:derives G (step V T n t u)) (HK:derives G (Le (square s) K)) :
 branch (ArithmeticOriginalStepProgram.left_rule q) G V R (Succ W) T (Succ V)
 (ArithmeticOriginalStepProgram.query n t u) (result C H s u).
Proof.
 pose proof (reflects G _ _ (field_bound G T (Succ V) Context [n;t;u] 2 HF)) as BO.
 pose proof (push 4 V G _ MH) as PMH;unfold raise in PMH;rewrite ArithmeticTermNodesProgram.model_rename in PMH.
 pose proof (push 4 V G _ HQ) as PHQ;unfold raise in PHQ;rewrite capacity_rename in PHQ.
 pose proof (push 4 V G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 4 V G _ HT) as PHT;unfold raise,count in PHT;rewrite ArithmeticTermNodesProgram.fact_rename in PHT.
 pose proof (push 4 V G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 pose proof (push 4 V G _ BO) as PBO;unfold raise in PBO;cbn [rename_formula rename_term] in PBO.
 unfold branch;rewrite ArithmeticOriginalStepProgram.left_size;unfold raise;rewrite result_rename.
 match goal with |-derives ?L _=>
 pose proof (argument L (ArithmeticOriginalStepProgram.left_rule q) R (Succ W) T (Succ V) Context
 [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 2)] [n;t;u] 1 eq_refl (here _ _)) as EI;
 pose proof (argument L (ArithmeticOriginalStepProgram.left_rule q) R (Succ W) T (Succ V) Context
 [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 2)] [n;t;u] 2 eq_refl (here _ _)) as EO;
 pose proof (recursive_premise L (ArithmeticOriginalStepProgram.left_rule q) R (Succ W) T (Succ V)
 (ArithmeticOriginalStepProgram.query n t u) 0 Context [Var 0;Var 1;Var 3] ltac:(destruct q;cbn;lia) eq_refl (here _ _)) as FS end.
 rewrite ArithmeticOriginalStepProgram.left_size in EI,EO,FS;cbn [nth] in EI,EO.
 eapply result_output;[exact EO|].
 eapply left_node;[relax PMH|relax PHQ|relax PHP| |exact FS| | |relax PHK].
 - eapply right_equality;[exact EI|exact (ArithmeticBinaryConstructors.first_bound _ (tag q) (Var 1) (Var 2))].
 - eapply ArithmeticTermNodesBounds.transport;[apply symmetry;exact EI|apply eq_reflexivity|relax PHT].
 - eapply left_equality;[apply symmetry;exact EO|relax PBO].
Defined.
Definition right_branch G q W R V T C H K n t u s
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K)) (HP:derives G (before (property W R V T C H K) t))
 (HT:derives G (count C H t s)) (HF:derives G (step V T n t u)) (HK:derives G (Le (square s) K)) :
 branch (ArithmeticOriginalStepProgram.right_rule q) G V R (Succ W) T (Succ V)
 (ArithmeticOriginalStepProgram.query n t u) (result C H s u).
Proof.
 pose proof (reflects G _ _ (field_bound G T (Succ V) Context [n;t;u] 2 HF)) as BO.
 pose proof (push 4 V G _ MH) as PMH;unfold raise in PMH;rewrite ArithmeticTermNodesProgram.model_rename in PMH.
 pose proof (push 4 V G _ HQ) as PHQ;unfold raise in PHQ;rewrite capacity_rename in PHQ.
 pose proof (push 4 V G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 4 V G _ HT) as PHT;unfold raise,count in PHT;rewrite ArithmeticTermNodesProgram.fact_rename in PHT.
 pose proof (push 4 V G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 pose proof (push 4 V G _ BO) as PBO;unfold raise in PBO;cbn [rename_formula rename_term] in PBO.
 unfold branch;rewrite ArithmeticOriginalStepProgram.right_size;unfold raise;rewrite result_rename.
 match goal with |-derives ?L _=>
 pose proof (argument L (ArithmeticOriginalStepProgram.right_rule q) R (Succ W) T (Succ V) Context
 [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 1) (Var 3)] [n;t;u] 1 eq_refl (here _ _)) as EI;
 pose proof (argument L (ArithmeticOriginalStepProgram.right_rule q) R (Succ W) T (Succ V) Context
 [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 1) (Var 3)] [n;t;u] 2 eq_refl (here _ _)) as EO;
 pose proof (recursive_premise L (ArithmeticOriginalStepProgram.right_rule q) R (Succ W) T (Succ V)
 (ArithmeticOriginalStepProgram.query n t u) 0 Context [next q (Var 0);Var 2;Var 3] ltac:(destruct q;cbn;lia) eq_refl (here _ _)) as FS end.
 rewrite ArithmeticOriginalStepProgram.right_size in EI,EO,FS;cbn [nth] in EI,EO.
 eapply result_output;[exact EO|].
 eapply right_node;[relax PMH|relax PHQ|relax PHP| |exact FS| | |relax PHK].
 - eapply right_equality;[exact EI|exact (ArithmeticBinaryConstructors.second_bound _ (tag q) (Var 1) (Var 2))].
 - eapply ArithmeticTermNodesBounds.transport;[apply symmetry;exact EI|apply eq_reflexivity|relax PHT].
 - eapply left_equality;[apply symmetry;exact EO|relax PBO].
Defined.
Definition point_step G W R V T C H K t n u s
 (MR:derives G (model W R (Succ W)))
 (MT:derives G (ArithmeticOriginalStepProgram.model V R (Succ W) T))
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K)) (HP:derives G (before (property W R V T C H K) t))
 (HT:derives G (count C H t s)) (HF:derives G (step V T n t u)) (HK:derives G (Le (square s) K)) :
 derives G (result C H s u).
Proof.
 eapply ArithmeticOriginalStepProgram.cases;[|exact MT|exact HF].
 split;[eapply beta_branch;eassumption|].
 split;[eapply left_branch;eassumption|split;[eapply right_branch;eassumption|]].
 split;[eapply left_branch;eassumption|split;[eapply right_branch;eassumption|]].
 split;[eapply left_branch;eassumption|split;[eapply right_branch;eassumption|exact tt]].
Defined.
Definition at_step G W R V T C H K t
 (MR:derives G (model W R (Succ W)))
 (MT:derives G (ArithmeticOriginalStepProgram.model V R (Succ W) T))
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K)) (HP:derives G (before (property W R V T C H K) t)) : derives G (at_code W R V T C H K t).
Proof.
 pose proof (push 3 (Add V C) G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (push 3 (Add V C) G _ MT) as PMT;unfold raise in PMT;rewrite ArithmeticOriginalStepProgram.model_rename in PMT;cbn [rename_term] in PMT.
 pose proof (push 3 (Add V C) G _ MH) as PMH;unfold raise in PMH;rewrite ArithmeticTermNodesProgram.model_rename in PMH.
 pose proof (push 3 (Add V C) G _ HQ) as PHQ;unfold raise in PHQ;rewrite capacity_rename in PHQ.
 pose proof (push 3 (Add V C) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro.
 eapply point_step;[relax PMR|relax PMT|relax PMH|relax PHQ|relax PHP|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_bounded G W R V T C H K
 (MR:derives G (model W R (Succ W)))
 (MT:derives G (ArithmeticOriginalStepProgram.model V R (Succ W) T))
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K)) : derives G (All (property W R V T C H K)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticOriginalStepProgram.model_rename in PMT;cbn [rename_term] in PMT.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite ArithmeticTermNodesProgram.model_rename in PMH.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite capacity_rename in PHQ.
 apply all_intro,imp_intro;eapply at_step;[relax PMR|relax PMT|relax PMH|relax PHQ|].
 match goal with |-derives ?L _=>refine (eq_rect _ (fun A=>derives L A) _ _ (past_property W R V T C H K)) end;apply here.
Defined.
Definition bounded G W R V T C H K t n u s
 (MR:derives G (model W R (Succ W)))
 (MT:derives G (ArithmeticOriginalStepProgram.model V R (Succ W) T))
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K))
 (HT:derives G (count C H t s)) (HF:derives G (step V T n t u)) (HK:derives G (Le (square s) K)) : derives G (result C H s u).
Proof.
 pose proof (all_elim G _ t (all_bounded G W R V T C H K MR MT MH HQ)) as D;rewrite property_inst in D.
 exact (use_at G W R V T C H K t n u s D HT HF HK).
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 7
 (Imp (model (Var 6) (Var 5) (Succ (Var 6)))
 (Imp (ArithmeticOriginalStepProgram.model (Var 4) (Var 5) (Succ (Var 6)) (Var 3))
 (Imp (ArithmeticTermNodesProgram.model (Var 2) (Var 1))
 (Imp (capacity (Var 6) (Var 4) (Var 2) (Var 0)) (All (property (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 7 apply all_intro;do 4 apply imp_intro;apply all_bounded;[apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.
End ArithmeticOriginalStepNodes.
Print Assumptions ArithmeticOriginalStepNodes.bounded.
Print Assumptions ArithmeticOriginalStepNodes.universal.
