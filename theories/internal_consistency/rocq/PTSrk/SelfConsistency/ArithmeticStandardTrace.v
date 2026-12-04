(** Actual counted standard readback by bounded target-code induction.
    All target models remain fixed; output expansion count equals the accepted
    standard count, and the certificate budget is (j+1)*u. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticStandardProgram
 ArithmeticStandardTraceParameters ArithmeticStandardTraceSetup ArithmeticStandardTraceSyntax ArithmeticStandardTraceBudget ArithmeticStandardTraceSteps.
Module ArithmeticStandardTrace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardTraceParameters.ArithmeticStandardTraceParameters
 ArithmeticStandardTraceSetup.ArithmeticStandardTraceSetup ArithmeticStandardTraceSyntax.ArithmeticStandardTraceSyntax
 ArithmeticStandardTraceBudget.ArithmeticStandardTraceBudget.
Definition point_step G P u n t j (HC:derives G (conditions P)) (HP:derives G (before (property P) u))
 (HF:derives G (source P n t j u)) (HN:derives G (normal P n u)) (HB:derives G (Le (budget j u) (seed P))) :
 derives G (output P n t j u).
Proof.
 eapply ArithmeticStandardProgram.cases;[|exact (standard_model G P HC)|exact HF].
 split;[exact (ArithmeticStandardTraceSteps.leaf_branch G P false n t j u HC HN HB)|].
 split;[exact (ArithmeticStandardTraceSteps.leaf_branch G P true n t j u HC HN HB)|].
 split;[exact (ArithmeticStandardTraceSteps.node_branch G P PiNode n t j u HC HN HB HP)|].
 split;[exact (ArithmeticStandardTraceSteps.node_branch G P LamNode n t j u HC HN HB HP)|].
 split;[exact (ArithmeticStandardTraceSteps.node_branch G P AppNode n t j u HC HN HB HP)|exact tt].
Defined.
Definition at_step G P u (HC:derives G (conditions P)) (HP:derives G (before (property P) u)) : derives G (one_at P u).
Proof.
 pose proof (push 3 (standard_bound P) G _ HC) as PC;unfold raise in PC;rewrite conditions_rename in PC.
 pose proof (push 3 (standard_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro,imp_intro.
 eapply point_step;[relax PC|relax PP|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_constructed G P (HC:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ S HC) as PC;rewrite conditions_rename in PC.
 apply all_intro,imp_intro.
 match goal with |-derives ?C _=>assert (HP:derives C (before (property (rename_parameters S P)) (Var 0)))
 by (refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P));apply here) end.
 eapply at_step;[apply under;exact PC|exact HP].
Defined.
Definition readback G P n t j u (HC:derives G (conditions P))
 (HF:derives G (source P n t j u)) (HN:derives G (normal P n u)) (HB:derives G (Le (budget j u) (seed P))) :
 derives G (output P n t j u).
Proof.
 pose proof (all_elim G _ u (all_constructed G P HC)) as H;rewrite property_inst in H.
 exact (use_at G P u n t j H HF HN HB).
Defined.
End ArithmeticStandardTrace.
Print Assumptions ArithmeticStandardTrace.all_constructed.
Print Assumptions ArithmeticStandardTrace.readback.
