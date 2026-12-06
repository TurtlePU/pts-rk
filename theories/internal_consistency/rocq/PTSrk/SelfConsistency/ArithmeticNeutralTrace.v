(** Quantitative neutral application by bounded certificate induction.
    Actual trace and count witnesses are constructed in fixed target models;
    the certificate budget is q+1+j, charging each leading expansion once. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHeadReadbackEnvelope ArithmeticReadbackTraceProgram ArithmeticReadbackTraceBounds
 ArithmeticNeutralTraceParameters ArithmeticNeutralTraceSyntax ArithmeticNeutralTraceSetup ArithmeticNeutralTraceSteps ArithmeticNeutralTraceExpansionStep.
Module ArithmeticNeutralTrace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticNeutralTraceParameters.ArithmeticNeutralTraceParameters ArithmeticNeutralTraceSyntax.ArithmeticNeutralTraceSyntax
 ArithmeticNeutralTraceSetup.ArithmeticNeutralTraceSetup.
Definition point_step G P f d j (HS:derives G (conditions P)) (HP:derives G (before (property P) d))
 (HB:derives G (budget_bound P j)) (HJ:derives G (count_bound P j)) (HD:derives G (code_bound P d))
 (HF:derives G (source P f d)) (HC:derives G (count P d j)) : derives G (output P f j).
Proof.
 pose proof (ArithmeticReadbackTraceBounds.root_bounds G true (source_bound P) (normal_table P) (Succ (normal_bound P)) (source_table P)
  (ArithmeticHeadReadbackEnvelope.exponent (seed P) (intermediate P)) (context_length P) f d (function_target P) (source_model G P HS) HF) as BG.
 eapply ArithmeticReadbackTraceProgram.cases;[|exact (source_model G P HS)|exact HF].
 split;[exact (ArithmeticNeutralTraceSteps.atomic_step G P f d j HS HB HJ HD HC)|].
 split;[exact (ArithmeticNeutralTraceSteps.lambda_impossible G P f d j HS)|].
 split;[exact (ArithmeticNeutralTraceExpansionStep.expansion_step G P f d j HS HP HB HJ HD HC BG)|exact tt].
Defined.
Definition at_step G P d (HS:derives G (conditions P)) (HP:derives G (before (property P) d)) : derives G (one_at P d).
Proof.
 pose proof (push 2 (range P) G _ HS) as PS;unfold raise in PS;rewrite conditions_rename in PS.
 pose proof (push 2 (range P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro,imp_intro,imp_intro,imp_intro.
 eapply point_step;[relax PS|relax PP|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_constructed G P (HS:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ S HS) as PS;rewrite conditions_rename in PS.
 apply all_intro,imp_intro.
 match goal with |-derives ?C _=>
 assert (HP:derives C (before (property (rename_parameters S P)) (Var 0)))
 by (refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P));apply here) end.
 eapply at_step;[apply under;exact PS|exact HP].
Defined.
Definition neutral_application G P f d j (HS:derives G (conditions P))
 (HB:derives G (budget_bound P j)) (HJ:derives G (count_bound P j)) (HD:derives G (code_bound P d))
 (HF:derives G (source P f d)) (HC:derives G (count P d j)) : derives G (output P f j).
Proof.
 pose proof (all_elim G _ d (all_constructed G P HS)) as HA;rewrite property_inst in HA.
 exact (use_at G P d f j HA HB HJ HD HF HC).
Defined.
End ArithmeticNeutralTrace.
Print Assumptions ArithmeticNeutralTrace.all_constructed.
Print Assumptions ArithmeticNeutralTrace.neutral_application.
