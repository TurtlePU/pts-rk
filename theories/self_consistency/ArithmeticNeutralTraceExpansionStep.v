(** The actual expansion clause supplies the intermediate term and weak
    witness envelopes. Its unchanged continuation certificate is strictly smaller. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticPairDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticTraceSyntax ArithmeticHornProofs ArithmeticClauseInvariant ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackTraceProgram ArithmeticReadbackTraceBounds ArithmeticReadbackCostViews ArithmeticHeadReadbackEnvelope ArithmeticNeutralTraceParameters ArithmeticNeutralTraceSyntax ArithmeticNeutralTraceSetup ArithmeticNeutralTraceArithmetic ArithmeticNeutralTraceContinuation ArithmeticNeutralTraceSteps.
Module ArithmeticNeutralTraceExpansionStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallBounds.ArithmeticCallBounds ArithmeticPairDeductions.ArithmeticPairDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticTraceSyntax.ArithmeticTraceSyntax ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticReadbackTraceBounds.ArithmeticReadbackTraceBounds ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope ArithmeticNeutralTraceParameters.ArithmeticNeutralTraceParameters ArithmeticNeutralTraceSyntax.ArithmeticNeutralTraceSyntax ArithmeticNeutralTraceSetup.ArithmeticNeutralTraceSetup ArithmeticNeutralTraceArithmetic.ArithmeticNeutralTraceArithmetic.
Definition expansion_step G P f d j (HS:derives G (conditions P)) (HP:derives G (before (property P) d))
 (HB:derives G (budget_bound P j)) (HJ:derives G (count_bound P j))
 (HD:derives G (code_bound P d)) (HC:derives G (count P d j))
 (BG:derives G (bounds (exponent (seed P) (intermediate P)) (context_length P) f (function_target P))) :
 branch ArithmeticReadbackTraceProgram.expansion_rule G (source_bound P) (normal_table P) (Succ (normal_bound P)) (source_table P) (Succ (source_bound P))
 (ArithmeticNeutralTraceSteps.query P f d) (output P f j).
Proof.
 pose proof (push 7 (source_bound P) G _ HS) as PS;unfold raise in PS;rewrite conditions_rename in PS.
 pose proof (push 7 (source_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 7 (source_bound P) G _ HB) as PB;unfold raise in PB;rewrite budget_bound_rename in PB.
 pose proof (push 7 (source_bound P) G _ HJ) as PJ;unfold raise in PJ;rewrite count_bound_rename in PJ.
 pose proof (push 7 (source_bound P) G _ HD) as PD;unfold raise in PD;rewrite code_bound_rename in PD.
 pose proof (push 7 (source_bound P) G _ HC) as PC;unfold raise in PC;rewrite count_rename in PC.
 pose proof (push 7 (source_bound P) G _ BG) as PG;unfold raise in PG;rewrite bounds_rename,exponent_rename in PG.
 unfold branch,raise;rewrite output_rename.
 match goal with |-derives ?C _=>
  pose proof (ArithmeticRelativeHornArguments.argument C ArithmeticReadbackTraceProgram.expansion_rule (normal_table P) (Succ (normal_bound P)) (source_table P) (Succ (source_bound P))
   (ArithmeticReadbackTraceProgram.slot true) [Var 0;Var 1;Var 2;binary CConversion (Var 3) (Var 4);Var 5] (ArithmeticNeutralTraceSteps.arguments P f d) 0 eq_refl (here _ _)) as EE;
  pose proof (ArithmeticRelativeHornArguments.argument C ArithmeticReadbackTraceProgram.expansion_rule (normal_table P) (Succ (normal_bound P)) (source_table P) (Succ (source_bound P))
   (ArithmeticReadbackTraceProgram.slot true) [Var 0;Var 1;Var 2;binary CConversion (Var 3) (Var 4);Var 5] (ArithmeticNeutralTraceSteps.arguments P f d) 1 eq_refl (here _ _)) as EN;
  pose proof (ArithmeticRelativeHornArguments.argument C ArithmeticReadbackTraceProgram.expansion_rule (normal_table P) (Succ (normal_bound P)) (source_table P) (Succ (source_bound P))
   (ArithmeticReadbackTraceProgram.slot true) [Var 0;Var 1;Var 2;binary CConversion (Var 3) (Var 4);Var 5] (ArithmeticNeutralTraceSteps.arguments P f d) 2 eq_refl (here _ _)) as ET;
  pose proof (ArithmeticRelativeHornArguments.argument C ArithmeticReadbackTraceProgram.expansion_rule (normal_table P) (Succ (normal_bound P)) (source_table P) (Succ (source_bound P))
   (ArithmeticReadbackTraceProgram.slot true) [Var 0;Var 1;Var 2;binary CConversion (Var 3) (Var 4);Var 5] (ArithmeticNeutralTraceSteps.arguments P f d) 3 eq_refl (here _ _)) as ED;
  pose proof (ArithmeticRelativeHornArguments.argument C ArithmeticReadbackTraceProgram.expansion_rule (normal_table P) (Succ (normal_bound P)) (source_table P) (Succ (source_bound P))
   (ArithmeticReadbackTraceProgram.slot true) [Var 0;Var 1;Var 2;binary CConversion (Var 3) (Var 4);Var 5] (ArithmeticNeutralTraceSteps.arguments P f d) 4 eq_refl (here _ _)) as EU;
  pose proof (recursive_premise C ArithmeticReadbackTraceProgram.expansion_rule (normal_table P) (Succ (normal_bound P)) (source_table P) (Succ (source_bound P))
   (ArithmeticNeutralTraceSteps.query P f d) 0 (ArithmeticReadbackTraceProgram.slot true) [Var 0;Var 1;Var 6;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HR;
  pose proof (external_premise C ArithmeticReadbackTraceProgram.expansion_rule (normal_table P) (Succ (normal_bound P)) (source_table P) (Succ (source_bound P))
   (ArithmeticNeutralTraceSteps.query P f d) 0 (slot WeakTarget) [Var 1;Var 2;Var 3;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HW;
  pose proof (ArithmeticRelativeHornArguments.tests C ArithmeticReadbackTraceProgram.expansion_rule (normal_table P) (Succ (normal_bound P)) (source_table P) (Succ (source_bound P))
   (ArithmeticNeutralTraceSteps.query P f d) (here _ _)) as HG
 end.
 cbn [ArithmeticNeutralTraceSteps.arguments nth] in EE,EN,ET,ED,EU.
 cbn [ArithmeticClauseInvariant.tests ArithmeticReadbackTraceProgram.expansion_rule ArithmeticReadbackTraceProgram.root_guards
   ArithmeticReadbackTraceProgram.envelope_guard ArithmeticRelativeHornSyntax.body ArithmeticClauseFormula.conjunction
   ArithmeticHornProofs.constraint_formula ArithmeticTraceSyntax.functional map app] in HG.
 eapply ArithmeticNeutralTraceContinuation.continue;
 [apply under;exact PS|apply under;exact PP|eapply right_equality;[exact ED|apply second_bound]|apply under;exact PB|apply under;exact PJ| | | | | | | |].
 - eapply code_smaller;[apply forget_successor;eapply right_equality;[exact ED|apply second_bound]|apply under;exact PD].
 - eapply ArithmeticFactTransport.transport;[|exact HR].
   split;[exact EE|split;[exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EU|exact tt]]]]].
 - eapply and_left;apply under;exact PG.
 - eapply and_left;eapply and_right;apply under;exact PG.
 - eapply envelope_equal;[exact EE|apply eq_reflexivity|].
   eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HG.
 - eapply envelope_equal;[exact EE|apply eq_reflexivity|].
   eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HG.
 - eapply ArithmeticFactTransport.transport;[|exact HW].
   split;[exact EN|split;[exact ET|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ArithmeticReadbackCostViews.equal_fact;[apply symmetry;exact ED|apply eq_reflexivity|apply under;exact PC].
Defined.
End ArithmeticNeutralTraceExpansionStep.
Print Assumptions ArithmeticNeutralTraceExpansionStep.expansion_step.
