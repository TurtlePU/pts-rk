(** Bounded EA induction proves exact structural-count preservation for original Shift, at every cutoff. The model carrier can be supplied once for all outputs. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticShiftNodesSteps.
Module ArithmeticShiftNodes.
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

Import ArithmeticShiftNodesSteps.ArithmeticShiftNodesSteps.
Definition point_step G W T V H t k u s
 (MT:derives G (model W T (Succ W)))
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HP:derives G (before (property W T V H) t))
 (HC:derives G (count V H t s)) (HF:derives G (fact T (Succ W) Shift [k;t;u]))
 (HQ:derives G (Le (query u s) V)) : derives G (count V H u s).
Proof.
 eapply checker;[|exact MT|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [shift_sort;shift_below;shift_above;clause PiNode;clause LamNode;clause AppNode]
 G W T (Succ W) (invoke Shift [k;t;u]) (count V H u s)).
 split;[exact (copy_branch G shift_sort W T V H t k u s [Var 0;unary TSort (Var 1);unary TSort (Var 1)] eq_refl eq_refl HC)|].
 split;[exact (copy_branch G shift_below W T V H t k u s [Var 0;unary TVar (Var 1);unary TVar (Var 1)] eq_refl eq_refl HC)|].
 split;[eapply above_branch;eassumption|].
 split;[eapply node_branch;eassumption|].
 split;[eapply node_branch;eassumption|].
 split;[eapply node_branch;eassumption|exact tt].
Defined.
Definition at_step G W T V H t
 (MT:derives G (model W T (Succ W)))
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HP:derives G (before (property W T V H) t)) : derives G (at_code W T V H t).
Proof.
 pose proof (push 3 (Add W V) G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 3 (Add W V) G _ MN) as PN;unfold raise in PN;rewrite ArithmeticTermNodesProgram.model_rename in PN.
 pose proof (push 3 (Add W V) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
 eapply point_step;[relax PT|relax PN|relax PP|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_preserved G W T V H
 (MT:derives G (model W T (Succ W)))
 (MN:derives G (ArithmeticTermNodesProgram.model V H)) : derives G (All (property W T V H)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT;cbn [rename_term] in PT.
 pose proof (renaming _ _ Datatypes.S MN) as PN;rewrite ArithmeticTermNodesProgram.model_rename in PN.
 apply all_intro,imp_intro.
 eapply at_step;[apply under;exact PT|apply under;exact PN|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T V H)) end;apply here.
Defined.
Definition preserve G W T V H t k u s
 (MT:derives G (model W T (Succ W)))
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HC:derives G (count V H t s)) (HF:derives G (fact T (Succ W) Shift [k;t;u]))
 (HQ:derives G (Le (query u s) V)) : derives G (count V H u s).
Proof.
 pose proof (all_elim G _ t (all_preserved G W T V H MT MN)) as K;rewrite property_inst in K.
 exact (use_at G W T V H t k u s K HC HF HQ).
Defined.
Definition bounded_preserve G W T V H B t k u s
 (MT:derives G (model W T (Succ W)))
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HC:derives G (count V H t s)) (HF:derives G (fact T (Succ W) Shift [k;t;u]))
 (HS:derives G (Le s B)) (HQ:derives G (Le (query W B) V)) : derives G (count V H u s).
Proof.
 eapply preserve;[exact MT|exact MN|exact HC|exact HF|].
 eapply transitive;[apply query_monotone;[|exact HS]|exact HQ].
 apply reflects;exact (field_bound G T (Succ W) Shift [k;t;u] 2 HF).
Defined.
Definition universal : derives []
 (All (All (All (All (Imp (model (Var 3) (Var 2) (Succ (Var 3)))
 (Imp (ArithmeticTermNodesProgram.model (Var 1) (Var 0)) (All (property (Var 3) (Var 2) (Var 1) (Var 0))))))))).
Proof. apply all_intro,all_intro,all_intro,all_intro,imp_intro,imp_intro;apply all_preserved;[apply under,here|apply here]. Defined.
End ArithmeticShiftNodes.
Print Assumptions ArithmeticShiftNodes.preserve.
Print Assumptions ArithmeticShiftNodes.bounded_preserve.
Print Assumptions ArithmeticShiftNodes.universal.
