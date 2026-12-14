(** Atomic neutral construction and exclusion of the literal lambda case.
    Clause equalities retain the exact source, target and certificate fields. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticPairDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticReadbackTraceProgram ArithmeticReadbackCostViews ArithmeticHeadReadbackEnvelope ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticNeutralTraceParameters ArithmeticNeutralTraceSyntax ArithmeticNeutralTraceSetup ArithmeticNeutralTraceArithmetic ArithmeticNeutralTraceAssembly.
Module ArithmeticNeutralTraceSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallBounds.ArithmeticCallBounds ArithmeticPairDeductions.ArithmeticPairDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope ArithmeticNeutralTraceParameters.ArithmeticNeutralTraceParameters ArithmeticNeutralTraceSyntax.ArithmeticNeutralTraceSyntax ArithmeticNeutralTraceSetup.ArithmeticNeutralTraceSetup ArithmeticNeutralTraceArithmetic.ArithmeticNeutralTraceArithmetic.
Definition query P f d:=ArithmeticReadbackTraceProgram.query true (exponent (seed P) (intermediate P)) (context_length P) f d (function_target P).
Definition arguments P f d:=[exponent (seed P) (intermediate P);context_length P;f;d;function_target P].
Definition atomic_step G P f d j (HS:derives G (conditions P)) (HB:derives G (budget_bound P j)) (HJ:derives G (count_bound P j))
 (HD:derives G (code_bound P d)) (HC:derives G (count P d j)) :
 branch ArithmeticReadbackTraceProgram.atomic_rule G (source_bound P) (normal_table P) (Succ (normal_bound P)) (source_table P) (Succ (source_bound P)) (query P f d) (output P f j).
Proof.
 pose proof (push 5 (source_bound P) G _ HS) as PS;unfold raise in PS;rewrite conditions_rename in PS.
 pose proof (push 5 (source_bound P) G _ HB) as PB;unfold raise in PB;rewrite budget_bound_rename in PB.
 pose proof (push 5 (source_bound P) G _ HJ) as PJ;unfold raise in PJ;rewrite count_bound_rename in PJ.
 pose proof (push 5 (source_bound P) G _ HD) as PD;unfold raise in PD;rewrite code_bound_rename in PD.
 pose proof (push 5 (source_bound P) G _ HC) as PC;unfold raise in PC;rewrite count_rename in PC.
 unfold branch,raise;rewrite output_rename.
 match goal with |-derives ?C _=>
  pose proof (ArithmeticRelativeHornArguments.argument C ArithmeticReadbackTraceProgram.atomic_rule (normal_table P) (Succ (normal_bound P)) (source_table P) (Succ (source_bound P))
   (ArithmeticReadbackTraceProgram.slot true) [Var 0;Var 1;Var 2;unary CVar (Var 3);Var 4] (arguments P f d) 0 eq_refl (here _ _)) as EE;
  pose proof (ArithmeticRelativeHornArguments.argument C ArithmeticReadbackTraceProgram.atomic_rule (normal_table P) (Succ (normal_bound P)) (source_table P) (Succ (source_bound P))
   (ArithmeticReadbackTraceProgram.slot true) [Var 0;Var 1;Var 2;unary CVar (Var 3);Var 4] (arguments P f d) 1 eq_refl (here _ _)) as EN;
  pose proof (ArithmeticRelativeHornArguments.argument C ArithmeticReadbackTraceProgram.atomic_rule (normal_table P) (Succ (normal_bound P)) (source_table P) (Succ (source_bound P))
   (ArithmeticReadbackTraceProgram.slot true) [Var 0;Var 1;Var 2;unary CVar (Var 3);Var 4] (arguments P f d) 2 eq_refl (here _ _)) as ET;
  pose proof (ArithmeticRelativeHornArguments.argument C ArithmeticReadbackTraceProgram.atomic_rule (normal_table P) (Succ (normal_bound P)) (source_table P) (Succ (source_bound P))
   (ArithmeticReadbackTraceProgram.slot true) [Var 0;Var 1;Var 2;unary CVar (Var 3);Var 4] (arguments P f d) 3 eq_refl (here _ _)) as ED;
  pose proof (ArithmeticRelativeHornArguments.argument C ArithmeticReadbackTraceProgram.atomic_rule (normal_table P) (Succ (normal_bound P)) (source_table P) (Succ (source_bound P))
   (ArithmeticReadbackTraceProgram.slot true) [Var 0;Var 1;Var 2;unary CVar (Var 3);Var 4] (arguments P f d) 4 eq_refl (here _ _)) as EU;
  pose proof (recursive_premise C ArithmeticReadbackTraceProgram.atomic_rule (normal_table P) (Succ (normal_bound P)) (source_table P) (Succ (source_bound P))
   (query P f d) 0 (ArithmeticReadbackTraceProgram.slot false) [Var 0;Var 1;Var 2;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HA
 end.
 cbn [arguments nth] in EE,EN,ET,ED,EU.
 eapply ArithmeticNeutralTraceAssembly.atomic;
 [apply under;exact PS|apply under;exact PB|apply under;exact PJ| | |].
 - eapply code_smaller;[apply forget_successor;eapply right_equality;[exact ED|apply right_bound]|apply under;exact PD].
 - eapply ArithmeticFactTransport.transport;[|exact HA].
   split;[exact EE|split;[exact EN|split;[exact ET|split;[apply eq_reflexivity|split;[exact EU|exact tt]]]]].
 - eapply ArithmeticReadbackCostViews.atomic;[exact (cost_model _ _ (under _ _ _ PS))|].
   eapply ArithmeticReadbackCostViews.equal_fact;[apply symmetry;exact ED|apply eq_reflexivity|apply under;exact PC].
Defined.
Definition lambda_equal G a b t (HE:derives G (Eq (binary TLam a b) t)) : derives G (ArithmeticTypedEnvironmentSyntax.lambda t).
Proof.
 pose proof (eq_subst G (binary TLam a b) t (ArithmeticTypedEnvironmentSyntax.lambda (Var 0))) as D.
 unfold inst in D;rewrite !ArithmeticTypedEnvironmentSyntax.lambda_subst in D;cbn [subst_term replace_zero] in D.
 exact (D HE (ArithmeticTypedEnvironment.lambda_intro G a b)).
Defined.
Definition lambda_impossible G P f d j (HS:derives G (conditions P)) :
 branch ArithmeticReadbackTraceProgram.lambda_rule G (source_bound P) (normal_table P) (Succ (normal_bound P)) (source_table P) (Succ (source_bound P)) (query P f d) (output P f j).
Proof.
 pose proof (push 8 (source_bound P) G _ HS) as PS;unfold raise in PS;rewrite conditions_rename in PS.
 unfold branch,raise;rewrite output_rename.
 match goal with |-derives ?C _=>
  pose proof (ArithmeticRelativeHornArguments.argument C ArithmeticReadbackTraceProgram.lambda_rule (normal_table P) (Succ (normal_bound P)) (source_table P) (Succ (source_bound P))
   (ArithmeticReadbackTraceProgram.slot true) [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary CAbstraction (Var 4) (Var 5);binary TLam (Var 6) (Var 7)]
   (arguments P f d) 4 eq_refl (here _ _)) as EU
 end.
 cbn [arguments nth] in EU.
 apply false_elim;eapply imp_elim;[exact (neutral_target _ _ (under _ _ _ PS))|eapply lambda_equal;exact EU].
Defined.
End ArithmeticNeutralTraceSteps.
Print Assumptions ArithmeticNeutralTraceSteps.atomic_step.
Print Assumptions ArithmeticNeutralTraceSteps.lambda_impossible.
