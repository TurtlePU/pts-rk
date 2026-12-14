(** Actual models and explicit numerical capacities for head-path traces.
    No readback existence or target soundness is assumed by these conditions. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticHeadPathProgram ArithmeticReadbackTraceProgram ArithmeticReadbackCostProgram ArithmeticHeadReadbackEnvelope ArithmeticReadbackTraceBudget ArithmeticHeadTraceParameters.
Module ArithmeticHeadTraceSetup.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticHeadTraceParameters.ArithmeticHeadTraceParameters.
Definition path_model_f P:=ArithmeticHeadPathProgram.model (path_bound P) (normal_table P) (Succ (normal_bound P)) (path_table P).
Lemma path_model_bounded P : bounded (path_model_f P).
Proof. apply ArithmeticHeadPathProgram.model_bounded. Qed.
Lemma path_model_rename P f : rename_formula f (path_model_f P)=path_model_f (rename_parameters f P).
Proof. destruct P;unfold path_model_f,rename_parameters,map_parameters;cbn [seed intermediate path_bound path_table normal_bound normal_table trace_bound trace_table cost_bound cost_table final_target rename_formula];rewrite ?ArithmeticHeadPathProgram.model_rename;reflexivity. Qed.
Lemma path_model_subst P f : subst_formula f (path_model_f P)=path_model_f (subst_parameters f P).
Proof. destruct P;unfold path_model_f,subst_parameters,map_parameters;cbn [seed intermediate path_bound path_table normal_bound normal_table trace_bound trace_table cost_bound cost_table final_target subst_formula];rewrite ?ArithmeticHeadPathProgram.model_subst;reflexivity. Qed.
Definition trace_model_f P:=ArithmeticReadbackTraceProgram.model (trace_bound P) (normal_table P) (Succ (normal_bound P)) (trace_table P).
Lemma trace_model_bounded P : bounded (trace_model_f P).
Proof. apply ArithmeticReadbackTraceProgram.model_bounded. Qed.
Lemma trace_model_rename P f : rename_formula f (trace_model_f P)=trace_model_f (rename_parameters f P).
Proof. destruct P;unfold trace_model_f,rename_parameters,map_parameters;cbn [seed intermediate path_bound path_table normal_bound normal_table trace_bound trace_table cost_bound cost_table final_target rename_formula];rewrite ?ArithmeticReadbackTraceProgram.model_rename;reflexivity. Qed.
Lemma trace_model_subst P f : subst_formula f (trace_model_f P)=trace_model_f (subst_parameters f P).
Proof. destruct P;unfold trace_model_f,subst_parameters,map_parameters;cbn [seed intermediate path_bound path_table normal_bound normal_table trace_bound trace_table cost_bound cost_table final_target subst_formula];rewrite ?ArithmeticReadbackTraceProgram.model_subst;reflexivity. Qed.
Definition cost_model_f P:=ArithmeticReadbackCostProgram.model (cost_bound P) (normal_table P) (Succ (normal_bound P)) (cost_table P).
Lemma cost_model_bounded P : bounded (cost_model_f P).
Proof. apply ArithmeticReadbackCostProgram.model_bounded. Qed.
Lemma cost_model_rename P f : rename_formula f (cost_model_f P)=cost_model_f (rename_parameters f P).
Proof. destruct P;unfold cost_model_f,rename_parameters,map_parameters;cbn [seed intermediate path_bound path_table normal_bound normal_table trace_bound trace_table cost_bound cost_table final_target rename_formula];rewrite ?ArithmeticReadbackCostProgram.model_rename;reflexivity. Qed.
Lemma cost_model_subst P f : subst_formula f (cost_model_f P)=cost_model_f (subst_parameters f P).
Proof. destruct P;unfold cost_model_f,subst_parameters,map_parameters;cbn [seed intermediate path_bound path_table normal_bound normal_table trace_bound trace_table cost_bound cost_table final_target subst_formula];rewrite ?ArithmeticReadbackCostProgram.model_subst;reflexivity. Qed.
Definition trace_capacity_f P:=Le (ArithmeticReadbackTraceBudget.trace_limit (seed P)) (trace_bound P).
Lemma trace_capacity_bounded P : bounded (trace_capacity_f P).
Proof. constructor. Qed.
Lemma trace_capacity_rename P f : rename_formula f (trace_capacity_f P)=trace_capacity_f (rename_parameters f P).
Proof. destruct P;unfold trace_capacity_f,rename_parameters,map_parameters;cbn [seed intermediate path_bound path_table normal_bound normal_table trace_bound trace_table cost_bound cost_table final_target rename_formula];rewrite ?ArithmeticReadbackTraceBudget.trace_limit_rename;reflexivity. Qed.
Lemma trace_capacity_subst P f : subst_formula f (trace_capacity_f P)=trace_capacity_f (subst_parameters f P).
Proof. destruct P;unfold trace_capacity_f,subst_parameters,map_parameters;cbn [seed intermediate path_bound path_table normal_bound normal_table trace_bound trace_table cost_bound cost_table final_target subst_formula];rewrite ?ArithmeticReadbackTraceBudget.trace_limit_subst;reflexivity. Qed.
Definition cost_capacity_f P:=Le (ArithmeticReadbackTraceBudget.cost_limit (seed P)) (cost_bound P).
Lemma cost_capacity_bounded P : bounded (cost_capacity_f P).
Proof. constructor. Qed.
Lemma cost_capacity_rename P f : rename_formula f (cost_capacity_f P)=cost_capacity_f (rename_parameters f P).
Proof. destruct P;unfold cost_capacity_f,rename_parameters,map_parameters;cbn [seed intermediate path_bound path_table normal_bound normal_table trace_bound trace_table cost_bound cost_table final_target rename_formula];rewrite ?ArithmeticReadbackTraceBudget.cost_limit_rename;reflexivity. Qed.
Lemma cost_capacity_subst P f : subst_formula f (cost_capacity_f P)=cost_capacity_f (subst_parameters f P).
Proof. destruct P;unfold cost_capacity_f,subst_parameters,map_parameters;cbn [seed intermediate path_bound path_table normal_bound normal_table trace_bound trace_table cost_bound cost_table final_target subst_formula];rewrite ?ArithmeticReadbackTraceBudget.cost_limit_subst;reflexivity. Qed.
Definition path_size_f P:=Le (path_bound P) (seed P).
Lemma path_size_bounded P : bounded (path_size_f P).
Proof. constructor. Qed.
Lemma path_size_rename P f : rename_formula f (path_size_f P)=path_size_f (rename_parameters f P).
Proof. destruct P;unfold path_size_f,rename_parameters,map_parameters;cbn [seed intermediate path_bound path_table normal_bound normal_table trace_bound trace_table cost_bound cost_table final_target rename_formula];reflexivity. Qed.
Lemma path_size_subst P f : subst_formula f (path_size_f P)=path_size_f (subst_parameters f P).
Proof. destruct P;unfold path_size_f,subst_parameters,map_parameters;cbn [seed intermediate path_bound path_table normal_bound normal_table trace_bound trace_table cost_bound cost_table final_target subst_formula];reflexivity. Qed.
Definition intermediate_size_f P:=Le (intermediate P) (seed P).
Lemma intermediate_size_bounded P : bounded (intermediate_size_f P).
Proof. constructor. Qed.
Lemma intermediate_size_rename P f : rename_formula f (intermediate_size_f P)=intermediate_size_f (rename_parameters f P).
Proof. destruct P;unfold intermediate_size_f,rename_parameters,map_parameters;cbn [seed intermediate path_bound path_table normal_bound normal_table trace_bound trace_table cost_bound cost_table final_target rename_formula];reflexivity. Qed.
Lemma intermediate_size_subst P f : subst_formula f (intermediate_size_f P)=intermediate_size_f (subst_parameters f P).
Proof. destruct P;unfold intermediate_size_f,subst_parameters,map_parameters;cbn [seed intermediate path_bound path_table normal_bound normal_table trace_bound trace_table cost_bound cost_table final_target subst_formula];reflexivity. Qed.
Definition conditions P:=And (path_model_f P) (And (trace_model_f P) (And (cost_model_f P) (And (trace_capacity_f P) (And (cost_capacity_f P) (And (path_size_f P) (And (intermediate_size_f P) (Eq Zero Zero))))))).
Lemma conditions_bounded P : bounded (conditions P).
Proof. unfold conditions;apply bounded_and;[apply path_model_bounded|];apply bounded_and;[apply trace_model_bounded|];apply bounded_and;[apply cost_model_bounded|];apply bounded_and;[apply trace_capacity_bounded|];apply bounded_and;[apply cost_capacity_bounded|];apply bounded_and;[apply path_size_bounded|];apply bounded_and;[apply intermediate_size_bounded|];constructor. Qed.
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite path_model_rename,trace_model_rename,cost_model_rename,trace_capacity_rename,cost_capacity_rename,path_size_rename,intermediate_size_rename;reflexivity. Qed.
Lemma conditions_subst P f : subst_formula f (conditions P)=conditions (subst_parameters f P).
Proof. unfold conditions;cbn [subst_formula];rewrite path_model_subst,trace_model_subst,cost_model_subst,trace_capacity_subst,cost_capacity_subst,path_size_subst,intermediate_size_subst;reflexivity. Qed.
Definition path_model G P (H:derives G (conditions P)) : derives G (path_model_f P).
Proof. exact (and_left _ _ _ H). Defined.
Definition trace_model G P (H:derives G (conditions P)) : derives G (trace_model_f P).
Proof. eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition cost_model G P (H:derives G (conditions P)) : derives G (cost_model_f P).
Proof. eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition trace_capacity G P (H:derives G (conditions P)) : derives G (trace_capacity_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition cost_capacity G P (H:derives G (conditions P)) : derives G (cost_capacity_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition path_size G P (H:derives G (conditions P)) : derives G (path_size_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition intermediate_size G P (H:derives G (conditions P)) : derives G (intermediate_size_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
End ArithmeticHeadTraceSetup.
Print Assumptions ArithmeticHeadTraceSetup.conditions_bounded.
Print Assumptions ArithmeticHeadTraceSetup.trace_model.
