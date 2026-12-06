(** Fixed models, numerical capacities and the given argument readback for
    neutral application. No function/output trace or totality is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax ArithmeticHornModelSubstitution ArithmeticReadbackTraceProgram ArithmeticReadbackCostProgram ArithmeticHeadReadbackEnvelope ArithmeticReadbackTraceBudget ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticTypedEnvironmentSyntax ArithmeticNeutralTraceParameters.
Module ArithmeticNeutralTraceSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticNeutralTraceParameters.ArithmeticNeutralTraceParameters.
Lemma normalized_bounded V R m T n : bounded (ArithmeticNormalizedFacts.model V R m T n).
Proof. apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded. Qed.
Lemma normalized_subst V R m T n f : subst_formula f (ArithmeticNormalizedFacts.model V R m T n)=ArithmeticNormalizedFacts.model (subst_term f V) (subst_term f R) (subst_term f m) (subst_term f T) (subst_term f n).
Proof. unfold ArithmeticNormalizedFacts.model;rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Definition normal_model_f P:=ArithmeticNormalizedFacts.model (normal_bound P) (syntax_table P) (syntax_size P) (normal_table P) (Succ (normal_bound P)).
Lemma normal_model_bounded P : bounded (normal_model_f P).
Proof. apply normalized_bounded. Qed.
Lemma normal_model_rename P f : rename_formula f (normal_model_f P)=normal_model_f (rename_parameters f P).
Proof. destruct P;unfold normal_model_f,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_formula];rewrite ?ArithmeticNormalizedFacts.model_rename;reflexivity. Qed.
Lemma normal_model_subst P f : subst_formula f (normal_model_f P)=normal_model_f (subst_parameters f P).
Proof. destruct P;unfold normal_model_f,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_formula];rewrite ?normalized_subst;reflexivity. Qed.
Definition source_model_f P:=ArithmeticReadbackTraceProgram.model (source_bound P) (normal_table P) (Succ (normal_bound P)) (source_table P).
Lemma source_model_bounded P : bounded (source_model_f P).
Proof. apply ArithmeticReadbackTraceProgram.model_bounded. Qed.
Lemma source_model_rename P f : rename_formula f (source_model_f P)=source_model_f (rename_parameters f P).
Proof. destruct P;unfold source_model_f,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_formula];rewrite ?ArithmeticReadbackTraceProgram.model_rename;reflexivity. Qed.
Lemma source_model_subst P f : subst_formula f (source_model_f P)=source_model_f (subst_parameters f P).
Proof. destruct P;unfold source_model_f,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_formula];rewrite ?ArithmeticReadbackTraceProgram.model_subst;reflexivity. Qed.
Definition target_model_f P:=ArithmeticReadbackTraceProgram.model (target_bound P) (normal_table P) (Succ (normal_bound P)) (target_table P).
Lemma target_model_bounded P : bounded (target_model_f P).
Proof. apply ArithmeticReadbackTraceProgram.model_bounded. Qed.
Lemma target_model_rename P f : rename_formula f (target_model_f P)=target_model_f (rename_parameters f P).
Proof. destruct P;unfold target_model_f,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_formula];rewrite ?ArithmeticReadbackTraceProgram.model_rename;reflexivity. Qed.
Lemma target_model_subst P f : subst_formula f (target_model_f P)=target_model_f (subst_parameters f P).
Proof. destruct P;unfold target_model_f,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_formula];rewrite ?ArithmeticReadbackTraceProgram.model_subst;reflexivity. Qed.
Definition cost_model_f P:=ArithmeticReadbackCostProgram.model (cost_bound P) (normal_table P) (Succ (normal_bound P)) (cost_table P).
Lemma cost_model_bounded P : bounded (cost_model_f P).
Proof. apply ArithmeticReadbackCostProgram.model_bounded. Qed.
Lemma cost_model_rename P f : rename_formula f (cost_model_f P)=cost_model_f (rename_parameters f P).
Proof. destruct P;unfold cost_model_f,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_formula];rewrite ?ArithmeticReadbackCostProgram.model_rename;reflexivity. Qed.
Lemma cost_model_subst P f : subst_formula f (cost_model_f P)=cost_model_f (subst_parameters f P).
Proof. destruct P;unfold cost_model_f,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_formula];rewrite ?ArithmeticReadbackCostProgram.model_subst;reflexivity. Qed.
Definition normal_capacity_f P:=Le (ArithmeticHeadReadbackEnvelope.limit (seed P)) (normal_bound P).
Lemma normal_capacity_bounded P : bounded (normal_capacity_f P).
Proof. constructor. Qed.
Lemma normal_capacity_rename P f : rename_formula f (normal_capacity_f P)=normal_capacity_f (rename_parameters f P).
Proof. destruct P;unfold normal_capacity_f,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_formula];rewrite ?ArithmeticHeadReadbackEnvelope.limit_rename;reflexivity. Qed.
Lemma normal_capacity_subst P f : subst_formula f (normal_capacity_f P)=normal_capacity_f (subst_parameters f P).
Proof. destruct P;unfold normal_capacity_f,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_formula];rewrite ?ArithmeticHeadReadbackEnvelope.limit_subst;reflexivity. Qed.
Definition trace_capacity_f P:=Le (ArithmeticReadbackTraceBudget.trace_limit (seed P)) (target_bound P).
Lemma trace_capacity_bounded P : bounded (trace_capacity_f P).
Proof. constructor. Qed.
Lemma trace_capacity_rename P f : rename_formula f (trace_capacity_f P)=trace_capacity_f (rename_parameters f P).
Proof. destruct P;unfold trace_capacity_f,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_formula];rewrite ?ArithmeticReadbackTraceBudget.trace_limit_rename;reflexivity. Qed.
Lemma trace_capacity_subst P f : subst_formula f (trace_capacity_f P)=trace_capacity_f (subst_parameters f P).
Proof. destruct P;unfold trace_capacity_f,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_formula];rewrite ?ArithmeticReadbackTraceBudget.trace_limit_subst;reflexivity. Qed.
Definition cost_capacity_f P:=Le (ArithmeticReadbackTraceBudget.cost_limit (seed P)) (cost_bound P).
Lemma cost_capacity_bounded P : bounded (cost_capacity_f P).
Proof. constructor. Qed.
Lemma cost_capacity_rename P f : rename_formula f (cost_capacity_f P)=cost_capacity_f (rename_parameters f P).
Proof. destruct P;unfold cost_capacity_f,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_formula];rewrite ?ArithmeticReadbackTraceBudget.cost_limit_rename;reflexivity. Qed.
Lemma cost_capacity_subst P f : subst_formula f (cost_capacity_f P)=cost_capacity_f (subst_parameters f P).
Proof. destruct P;unfold cost_capacity_f,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_formula];rewrite ?ArithmeticReadbackTraceBudget.cost_limit_subst;reflexivity. Qed.
Definition intermediate_budget_f P:=Le (intermediate P) (certificate_index P).
Lemma intermediate_budget_bounded P : bounded (intermediate_budget_f P).
Proof. constructor. Qed.
Lemma intermediate_budget_rename P f : rename_formula f (intermediate_budget_f P)=intermediate_budget_f (rename_parameters f P).
Proof. destruct P;unfold intermediate_budget_f,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_formula];reflexivity. Qed.
Lemma intermediate_budget_subst P f : subst_formula f (intermediate_budget_f P)=intermediate_budget_f (subst_parameters f P).
Proof. destruct P;unfold intermediate_budget_f,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_formula];reflexivity. Qed.
Definition argument_read_f P:=ArithmeticReadbackTraceProgram.fact (source_bound P) (source_table P) true (exponent (seed P) (intermediate P)) (context_length P) (argument P) (argument_certificate P) (argument_target P).
Lemma argument_read_bounded P : bounded (argument_read_f P).
Proof. apply ArithmeticReadbackTraceProgram.fact_bounded. Qed.
Lemma argument_read_rename P f : rename_formula f (argument_read_f P)=argument_read_f (rename_parameters f P).
Proof. destruct P;unfold argument_read_f,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_formula];rewrite ?ArithmeticReadbackTraceProgram.fact_rename;rewrite ?exponent_rename;reflexivity. Qed.
Lemma argument_read_subst P f : subst_formula f (argument_read_f P)=argument_read_f (subst_parameters f P).
Proof. destruct P;unfold argument_read_f,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_formula];rewrite ?ArithmeticReadbackTraceProgram.fact_subst;rewrite ?exponent_subst;reflexivity. Qed.
Definition argument_code_f P:=envelope (exponent (seed P) (certificate_index P)) (argument_certificate P).
Lemma argument_code_bounded P : bounded (argument_code_f P).
Proof. constructor. Qed.
Lemma argument_code_rename P f : rename_formula f (argument_code_f P)=argument_code_f (rename_parameters f P).
Proof. destruct P;unfold argument_code_f,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_formula];rewrite ?ArithmeticCallEnvelope.envelope_rename;rewrite ?exponent_rename;reflexivity. Qed.
Lemma argument_code_subst P f : subst_formula f (argument_code_f P)=argument_code_f (subst_parameters f P).
Proof. destruct P;unfold argument_code_f,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_formula];rewrite ?ArithmeticNaturalTotality.envelope_subst;rewrite ?exponent_subst;reflexivity. Qed.
Definition argument_cost_f P:=ArithmeticReadbackCostProgram.fact (cost_bound P) (cost_table P) true (argument_certificate P) (argument_count P).
Lemma argument_cost_bounded P : bounded (argument_cost_f P).
Proof. apply ArithmeticReadbackCostProgram.fact_bounded. Qed.
Lemma argument_cost_rename P f : rename_formula f (argument_cost_f P)=argument_cost_f (rename_parameters f P).
Proof. destruct P;unfold argument_cost_f,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_formula];rewrite ?ArithmeticReadbackCostProgram.fact_rename;reflexivity. Qed.
Lemma argument_cost_subst P f : subst_formula f (argument_cost_f P)=argument_cost_f (subst_parameters f P).
Proof. destruct P;unfold argument_cost_f,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_formula];rewrite ?ArithmeticReadbackCostProgram.fact_subst;reflexivity. Qed.
Definition argument_scope_f P:=ArithmeticCheckerFacts.fact (syntax_table P) (syntax_size P) Scope [context_length P;argument P].
Lemma argument_scope_bounded P : bounded (argument_scope_f P).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Lemma argument_scope_rename P f : rename_formula f (argument_scope_f P)=argument_scope_f (rename_parameters f P).
Proof. destruct P;unfold argument_scope_f,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_formula];rewrite ?ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma argument_scope_subst P f : subst_formula f (argument_scope_f P)=argument_scope_f (subst_parameters f P).
Proof. destruct P;unfold argument_scope_f,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_formula];rewrite ?ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition neutral_target_f P:=Not (ArithmeticTypedEnvironmentSyntax.lambda (function_target P)).
Lemma neutral_target_bounded P : bounded (neutral_target_f P).
Proof. apply bounded_imp;[apply ArithmeticTypedEnvironmentSyntax.lambda_bounded|constructor]. Qed.
Lemma neutral_target_rename P f : rename_formula f (neutral_target_f P)=neutral_target_f (rename_parameters f P).
Proof. destruct P;unfold neutral_target_f,Not,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_formula];rewrite ?ArithmeticTypedEnvironmentSyntax.lambda_rename;reflexivity. Qed.
Lemma neutral_target_subst P f : subst_formula f (neutral_target_f P)=neutral_target_f (subst_parameters f P).
Proof. destruct P;unfold neutral_target_f,Not,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_formula];rewrite ?ArithmeticTypedEnvironmentSyntax.lambda_subst;reflexivity. Qed.
Definition conditions P:=And (normal_model_f P) (And (source_model_f P) (And (target_model_f P) (And (cost_model_f P) (And (normal_capacity_f P) (And (trace_capacity_f P) (And (cost_capacity_f P) (And (intermediate_budget_f P) (And (argument_read_f P) (And (argument_code_f P) (And (argument_cost_f P) (And (argument_scope_f P) (And (neutral_target_f P) (Eq Zero Zero))))))))))))).
Lemma conditions_bounded P : bounded (conditions P).
Proof. unfold conditions;apply bounded_and;[apply normal_model_bounded|];apply bounded_and;[apply source_model_bounded|];apply bounded_and;[apply target_model_bounded|];apply bounded_and;[apply cost_model_bounded|];apply bounded_and;[apply normal_capacity_bounded|];apply bounded_and;[apply trace_capacity_bounded|];apply bounded_and;[apply cost_capacity_bounded|];apply bounded_and;[apply intermediate_budget_bounded|];apply bounded_and;[apply argument_read_bounded|];apply bounded_and;[apply argument_code_bounded|];apply bounded_and;[apply argument_cost_bounded|];apply bounded_and;[apply argument_scope_bounded|];apply bounded_and;[apply neutral_target_bounded|];constructor. Qed.
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite normal_model_rename,source_model_rename,target_model_rename,cost_model_rename,normal_capacity_rename,trace_capacity_rename,cost_capacity_rename,intermediate_budget_rename,argument_read_rename,argument_code_rename,argument_cost_rename,argument_scope_rename,neutral_target_rename;reflexivity. Qed.
Lemma conditions_subst P f : subst_formula f (conditions P)=conditions (subst_parameters f P).
Proof. unfold conditions;cbn [subst_formula];rewrite normal_model_subst,source_model_subst,target_model_subst,cost_model_subst,normal_capacity_subst,trace_capacity_subst,cost_capacity_subst,intermediate_budget_subst,argument_read_subst,argument_code_subst,argument_cost_subst,argument_scope_subst,neutral_target_subst;reflexivity. Qed.
Definition normal_model G P (H:derives G (conditions P)) : derives G (normal_model_f P).
Proof. exact (and_left _ _ _ H). Defined.
Definition source_model G P (H:derives G (conditions P)) : derives G (source_model_f P).
Proof. eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition target_model G P (H:derives G (conditions P)) : derives G (target_model_f P).
Proof. eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition cost_model G P (H:derives G (conditions P)) : derives G (cost_model_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition normal_capacity G P (H:derives G (conditions P)) : derives G (normal_capacity_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition trace_capacity G P (H:derives G (conditions P)) : derives G (trace_capacity_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition cost_capacity G P (H:derives G (conditions P)) : derives G (cost_capacity_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition intermediate_budget G P (H:derives G (conditions P)) : derives G (intermediate_budget_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition argument_read G P (H:derives G (conditions P)) : derives G (argument_read_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition argument_code G P (H:derives G (conditions P)) : derives G (argument_code_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition argument_cost G P (H:derives G (conditions P)) : derives G (argument_cost_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition argument_scope G P (H:derives G (conditions P)) : derives G (argument_scope_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition neutral_target G P (H:derives G (conditions P)) : derives G (neutral_target_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
End ArithmeticNeutralTraceSetup.
Print Assumptions ArithmeticNeutralTraceSetup.conditions_bounded.
Print Assumptions ArithmeticNeutralTraceSetup.argument_read.
