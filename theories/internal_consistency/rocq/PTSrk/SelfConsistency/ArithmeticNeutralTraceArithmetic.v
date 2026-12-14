(** Arithmetic side conditions for neutral certificate induction, derived
    from the actual expansion budget and count. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticFormulaActions
 ArithmeticPairEnvelope ArithmeticHeadReadbackEnvelope ArithmeticReadbackTraceBudget ArithmeticReadbackTraceCarrier
 ArithmeticNeutralTraceParameters ArithmeticNeutralTraceSyntax ArithmeticNeutralTraceSetup.
Module ArithmeticNeutralTraceArithmetic.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallBounds.ArithmeticCallBounds ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope
 ArithmeticNeutralTraceParameters.ArithmeticNeutralTraceParameters ArithmeticNeutralTraceSyntax.ArithmeticNeutralTraceSyntax
 ArithmeticNeutralTraceSetup.ArithmeticNeutralTraceSetup.
Definition q_bound G P j (HB:derives G (budget_bound P j)) : derives G (Le (Succ (certificate_index P)) (seed P)).
Proof. eapply transitive;[apply ArithmeticReadbackTraceBudget.budget_base|exact HB]. Defined.
Definition i_bound G P j (HS:derives G (conditions P)) (HB:derives G (budget_bound P j)) : derives G (Le (Succ (intermediate P)) (seed P)).
Proof. eapply transitive;[apply successor_monotone;exact (intermediate_budget G P HS)|exact (q_bound G P j HB)]. Defined.
Definition i_budget G P j (HS:derives G (conditions P)) : derives G (Le (intermediate P) (ArithmeticReadbackTraceBudget.budget (certificate_index P) j)).
Proof. eapply transitive;[exact (intermediate_budget G P HS)|apply forget_successor,ArithmeticReadbackTraceBudget.budget_base]. Defined.
Definition budget_pred G P i j (HE:derives G (Le i j)) (HB:derives G (budget_bound P j)) : derives G (budget_bound P i).
Proof. eapply transitive;[apply ArithmeticReadbackTraceBudget.budget_monotone;exact HE|exact HB]. Defined.
Definition count_pred G P i j (HE:derives G (Le i j)) (HJ:derives G (count_bound P j)) : derives G (count_bound P i).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact HE|exact HJ]. Defined.
Definition code_smaller G P a d (HE:derives G (Le a d)) (HD:derives G (code_bound P d)) : derives G (code_bound P a).
Proof. eapply ArithmeticReadbackTraceCarrier.smaller;[exact HE|exact HD]. Defined.
Definition budget_step G P j (HB:derives G (budget_bound P (Succ j))) :
 derives G (Le (Succ (ArithmeticReadbackTraceBudget.budget (certificate_index P) j)) (seed P)).
Proof. eapply left_equality;[apply ArithmeticReadbackTraceBudget.budget_successor|exact HB]. Defined.
Definition count_step G P j (HJ:derives G (count_bound P (Succ j))) : derives G (Le (Succ (Add j (argument_count P))) (seed P)).
Proof. eapply left_equality;[apply left_successor|exact HJ]. Defined.
Definition output_index_equal G P f i j (HE:derives G (Eq i j)) (HR:derives G (output P f i)) : derives G (output P f j).
Proof.
 pose proof (eq_subst G i j (output (rename_parameters S P) (shift_term f) (Var 0))) as D.
 unfold inst in D;rewrite !output_subst,!parameters_inst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HR).
Defined.
End ArithmeticNeutralTraceArithmetic.
Print Assumptions ArithmeticNeutralTraceArithmetic.q_bound.
Print Assumptions ArithmeticNeutralTraceArithmetic.budget_step.
Print Assumptions ArithmeticNeutralTraceArithmetic.output_index_equal.
