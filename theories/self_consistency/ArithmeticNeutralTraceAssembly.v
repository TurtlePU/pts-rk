(** Assemble the neutral atomic/expansion results from the fixed setup.
    The result retains both the actual trace and the exact expansion count. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticPairEnvelope ArithmeticCallEnvelope
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHeadReadbackEnvelope ArithmeticReadbackTraceProgram ArithmeticReadbackTraceBounds ArithmeticReadbackCostProgram ArithmeticReadbackTraceBudget
 ArithmeticNeutralTraceOutput ArithmeticNeutralTraceAtomic ArithmeticNeutralTraceExpansion ArithmeticNeutralTraceParameters
 ArithmeticNeutralTraceSyntax ArithmeticNeutralTraceSetup ArithmeticNeutralTraceArithmetic.
Module ArithmeticNeutralTraceAssembly.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
 ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope ArithmeticNeutralTraceParameters.ArithmeticNeutralTraceParameters
 ArithmeticNeutralTraceSyntax.ArithmeticNeutralTraceSyntax ArithmeticNeutralTraceSetup.ArithmeticNeutralTraceSetup
 ArithmeticNeutralTraceArithmetic.ArithmeticNeutralTraceArithmetic.
Definition atomic G P f a j (HS:derives G (conditions P)) (HB:derives G (budget_bound P j)) (HJ:derives G (count_bound P j))
 (HD:derives G (code_bound P a))
 (HA:derives G (ArithmeticReadbackTraceProgram.fact (source_bound P) (source_table P) false (exponent (seed P) (intermediate P)) (context_length P) f a (function_target P)))
 (HC:derives G (ArithmeticReadbackCostProgram.fact (cost_bound P) (cost_table P) false a j)) : derives G (output P f j).
Proof.
 unfold output;eapply ArithmeticNeutralTraceOutput.budget_enlarge;[apply ArithmeticReadbackTraceBudget.budget_base|].
 eapply ArithmeticNeutralTraceAtomic.application;
 [exact (source_model G P HS)|exact (target_model G P HS)|exact (cost_model G P HS)|exact (i_bound G P j HS HB)|exact (q_bound G P j HB)|
  exact (trace_capacity G P HS)|exact (cost_capacity G P HS)|exact HA|exact (argument_read G P HS)|exact HD|exact (argument_code G P HS)|exact HJ|exact HC|exact (argument_cost G P HS)].
Defined.
Definition expansion_value G P f s w d j (HS:derives G (conditions P))
 (HB:derives G (budget_bound P (Succ j))) (HJ:derives G (count_bound P (Succ j)))
 (BN:derives G (envelope (exponent (seed P) (intermediate P)) (context_length P)))
 (BF:derives G (envelope (exponent (seed P) (intermediate P)) f))
 (BS:derives G (envelope (exponent (seed P) (intermediate P)) s))
 (BW:derives G (envelope (exponent (seed P) (intermediate P)) w))
 (HW:derives G (fact (normal_table P) (Succ (normal_bound P)) WeakTarget [context_length P;f;w;s]))
 (ED:derives G (envelope (exponent (seed P) (ArithmeticReadbackTraceBudget.budget (certificate_index P) j)) d))
 (HF:derives G (ArithmeticReadbackTraceProgram.fact (target_bound P) (target_table P) true
  (exponent (seed P) (Succ (intermediate P))) (context_length P) (binary TApp s (argument P)) d (binary TApp (function_target P) (argument_target P))))
 (CF:derives G (ArithmeticReadbackCostProgram.fact (cost_bound P) (cost_table P) true d (Add j (argument_count P)))) :
 derives G (output P f (Succ j)).
Proof.
 pose proof (ArithmeticReadbackTraceBounds.root_bounds G true (source_bound P) (normal_table P) (Succ (normal_bound P)) (source_table P)
  (exponent (seed P) (intermediate P)) (context_length P) (argument P) (argument_certificate P) (argument_target P)
  (source_model G P HS) (argument_read G P HS)) as BA.
 unfold output;eapply ArithmeticNeutralTraceOutput.budget_equal;[apply symmetry,ArithmeticReadbackTraceBudget.budget_successor|].
 eapply ArithmeticNeutralTraceOutput.count_equal;[apply symmetry,left_successor|].
 eapply ArithmeticNeutralTraceExpansion.value;
 [exact (normal_model G P HS)|exact (target_model G P HS)|exact (cost_model G P HS)|exact (normal_capacity G P HS)|
  exact (trace_capacity G P HS)|exact (cost_capacity G P HS)|exact (i_bound G P (Succ j) HS HB)|exact (budget_step G P j HB)|
  exact (i_budget G P j HS)|exact BN|exact BF|exact BS| |exact BW|exact HW|exact (argument_scope G P HS)|exact ED|exact HF|exact (count_step G P j HJ)|exact CF].
 eapply and_left;eapply and_right;exact BA.
Defined.
Definition expansion G P f s w j (HS:derives G (conditions P))
 (HB:derives G (budget_bound P (Succ j))) (HJ:derives G (count_bound P (Succ j)))
 (BN:derives G (envelope (exponent (seed P) (intermediate P)) (context_length P)))
 (BF:derives G (envelope (exponent (seed P) (intermediate P)) f))
 (BS:derives G (envelope (exponent (seed P) (intermediate P)) s))
 (BW:derives G (envelope (exponent (seed P) (intermediate P)) w))
 (HW:derives G (fact (normal_table P) (Succ (normal_bound P)) WeakTarget [context_length P;f;w;s]))
 (HR:derives G (output P s j)) : derives G (output P f (Succ j)).
Proof.
 pose proof (renaming _ _ S HS) as PS;rewrite conditions_rename in PS.
 pose proof (renaming _ _ S HB) as PB;rewrite budget_bound_rename in PB;cbn [rename_term] in PB.
 pose proof (renaming _ _ S HJ) as PJ;rewrite count_bound_rename in PJ;cbn [rename_term] in PJ.
 pose proof (renaming _ _ S BN) as PN;rewrite envelope_rename,exponent_rename in PN.
 pose proof (renaming _ _ S BF) as PF;rewrite envelope_rename,exponent_rename in PF.
 pose proof (renaming _ _ S BS) as PT;rewrite envelope_rename,exponent_rename in PT.
 pose proof (renaming _ _ S BW) as PW;rewrite envelope_rename,exponent_rename in PW.
 pose proof (renaming _ _ S HW) as PH;rewrite fact_rename in PH;cbn [map rename_term] in PH.
 eapply ex_elim;[exact HR|]. unfold shift_formula;rewrite output_rename;cbn [rename_term].
 eapply expansion_value;
 [apply under;exact PS|apply under;exact PB|apply under;exact PJ|apply under;exact PN|apply under;exact PF|apply under;exact PT|apply under;exact PW|
  apply under;exact PH|eapply and_left;eapply and_right;apply here|eapply and_left;eapply and_right;eapply and_right;apply here|
  eapply and_right;eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticNeutralTraceAssembly.
Print Assumptions ArithmeticNeutralTraceAssembly.atomic.
Print Assumptions ArithmeticNeutralTraceAssembly.expansion.
