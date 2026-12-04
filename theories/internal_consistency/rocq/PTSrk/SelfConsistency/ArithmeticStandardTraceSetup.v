(** Original and enlarged finite models with explicit capacity bounds.
    Enlarging syntax and semantic carriers is separate from trace recursion. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerFacts ArithmeticHornModelSubstitution ArithmeticNormalizedFacts ArithmeticNeutralTraceSetup ArithmeticStandardProgram ArithmeticHeadPathProgram ArithmeticReadbackTraceProgram ArithmeticReadbackCostProgram ArithmeticHeadReadbackEnvelope ArithmeticReadbackTraceBudget ArithmeticReadbackScopeBounds ArithmeticStandardTraceParameters.
Module ArithmeticStandardTraceSetup.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticStandardTraceParameters.ArithmeticStandardTraceParameters.
Definition syntax_model_f P:=ArithmeticCheckerFacts.model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P)).
Lemma syntax_model_bounded P : bounded (syntax_model_f P).
Proof. apply ArithmeticHornModelSubstitution.original_model_bounded. Qed.
Lemma syntax_model_rename P f : rename_formula f (syntax_model_f P)=syntax_model_f (rename_parameters f P).
Proof. destruct P;unfold syntax_model_f,rename_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table rename_formula];rewrite ?ArithmeticCheckerFacts.model_rename;reflexivity. Qed.
Lemma syntax_model_subst P f : subst_formula f (syntax_model_f P)=syntax_model_f (subst_parameters f P).
Proof. destruct P;unfold syntax_model_f,subst_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table subst_formula];rewrite ?ArithmeticHornModelSubstitution.original_model_subst;reflexivity. Qed.
Definition target_syntax_model_f P:=ArithmeticCheckerFacts.model (target_syntax_bound P) (target_syntax_table P) (Succ (target_syntax_bound P)).
Lemma target_syntax_model_bounded P : bounded (target_syntax_model_f P).
Proof. apply ArithmeticHornModelSubstitution.original_model_bounded. Qed.
Lemma target_syntax_model_rename P f : rename_formula f (target_syntax_model_f P)=target_syntax_model_f (rename_parameters f P).
Proof. destruct P;unfold target_syntax_model_f,rename_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table rename_formula];rewrite ?ArithmeticCheckerFacts.model_rename;reflexivity. Qed.
Lemma target_syntax_model_subst P f : subst_formula f (target_syntax_model_f P)=target_syntax_model_f (subst_parameters f P).
Proof. destruct P;unfold target_syntax_model_f,subst_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table subst_formula];rewrite ?ArithmeticHornModelSubstitution.original_model_subst;reflexivity. Qed.
Definition source_normal_model_f P:=ArithmeticNormalizedFacts.model (source_normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (source_normal_table P) (Succ (source_normal_bound P)).
Lemma source_normal_model_bounded P : bounded (source_normal_model_f P).
Proof. apply ArithmeticNeutralTraceSetup.normalized_bounded. Qed.
Lemma source_normal_model_rename P f : rename_formula f (source_normal_model_f P)=source_normal_model_f (rename_parameters f P).
Proof. destruct P;unfold source_normal_model_f,rename_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table rename_formula];rewrite ?ArithmeticNormalizedFacts.model_rename;reflexivity. Qed.
Lemma source_normal_model_subst P f : subst_formula f (source_normal_model_f P)=source_normal_model_f (subst_parameters f P).
Proof. destruct P;unfold source_normal_model_f,subst_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table subst_formula];rewrite ?ArithmeticNeutralTraceSetup.normalized_subst;reflexivity. Qed.
Definition normal_model_f P:=ArithmeticNormalizedFacts.model (normal_bound P) (target_syntax_table P) (Succ (target_syntax_bound P)) (normal_table P) (Succ (normal_bound P)).
Lemma normal_model_bounded P : bounded (normal_model_f P).
Proof. apply ArithmeticNeutralTraceSetup.normalized_bounded. Qed.
Lemma normal_model_rename P f : rename_formula f (normal_model_f P)=normal_model_f (rename_parameters f P).
Proof. destruct P;unfold normal_model_f,rename_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table rename_formula];rewrite ?ArithmeticNormalizedFacts.model_rename;reflexivity. Qed.
Lemma normal_model_subst P f : subst_formula f (normal_model_f P)=normal_model_f (subst_parameters f P).
Proof. destruct P;unfold normal_model_f,subst_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table subst_formula];rewrite ?ArithmeticNeutralTraceSetup.normalized_subst;reflexivity. Qed.
Definition path_model_f P:=ArithmeticHeadPathProgram.model (path_bound P) (source_normal_table P) (Succ (source_normal_bound P)) (path_table P).
Lemma path_model_bounded P : bounded (path_model_f P).
Proof. apply ArithmeticHeadPathProgram.model_bounded. Qed.
Lemma path_model_rename P f : rename_formula f (path_model_f P)=path_model_f (rename_parameters f P).
Proof. destruct P;unfold path_model_f,rename_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table rename_formula];rewrite ?ArithmeticHeadPathProgram.model_rename;reflexivity. Qed.
Lemma path_model_subst P f : subst_formula f (path_model_f P)=path_model_f (subst_parameters f P).
Proof. destruct P;unfold path_model_f,subst_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table subst_formula];rewrite ?ArithmeticHeadPathProgram.model_subst;reflexivity. Qed.
Definition lifted_path_model_f P:=ArithmeticHeadPathProgram.model (path_bound P) (normal_table P) (Succ (normal_bound P)) (lifted_path_table P).
Lemma lifted_path_model_bounded P : bounded (lifted_path_model_f P).
Proof. apply ArithmeticHeadPathProgram.model_bounded. Qed.
Lemma lifted_path_model_rename P f : rename_formula f (lifted_path_model_f P)=lifted_path_model_f (rename_parameters f P).
Proof. destruct P;unfold lifted_path_model_f,rename_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table rename_formula];rewrite ?ArithmeticHeadPathProgram.model_rename;reflexivity. Qed.
Lemma lifted_path_model_subst P f : subst_formula f (lifted_path_model_f P)=lifted_path_model_f (subst_parameters f P).
Proof. destruct P;unfold lifted_path_model_f,subst_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table subst_formula];rewrite ?ArithmeticHeadPathProgram.model_subst;reflexivity. Qed.
Definition standard_model_f P:=ArithmeticStandardProgram.model (standard_bound P) (path_table P) (Succ (path_bound P)) (standard_table P).
Lemma standard_model_bounded P : bounded (standard_model_f P).
Proof. apply ArithmeticStandardProgram.model_bounded. Qed.
Lemma standard_model_rename P f : rename_formula f (standard_model_f P)=standard_model_f (rename_parameters f P).
Proof. destruct P;unfold standard_model_f,rename_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table rename_formula];rewrite ?ArithmeticStandardProgram.model_rename;reflexivity. Qed.
Lemma standard_model_subst P f : subst_formula f (standard_model_f P)=standard_model_f (subst_parameters f P).
Proof. destruct P;unfold standard_model_f,subst_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table subst_formula];rewrite ?ArithmeticStandardProgram.model_subst;reflexivity. Qed.
Definition trace_model_f P:=ArithmeticReadbackTraceProgram.model (trace_bound P) (normal_table P) (Succ (normal_bound P)) (trace_table P).
Lemma trace_model_bounded P : bounded (trace_model_f P).
Proof. apply ArithmeticReadbackTraceProgram.model_bounded. Qed.
Lemma trace_model_rename P f : rename_formula f (trace_model_f P)=trace_model_f (rename_parameters f P).
Proof. destruct P;unfold trace_model_f,rename_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table rename_formula];rewrite ?ArithmeticReadbackTraceProgram.model_rename;reflexivity. Qed.
Lemma trace_model_subst P f : subst_formula f (trace_model_f P)=trace_model_f (subst_parameters f P).
Proof. destruct P;unfold trace_model_f,subst_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table subst_formula];rewrite ?ArithmeticReadbackTraceProgram.model_subst;reflexivity. Qed.
Definition cost_model_f P:=ArithmeticReadbackCostProgram.model (cost_bound P) (normal_table P) (Succ (normal_bound P)) (cost_table P).
Lemma cost_model_bounded P : bounded (cost_model_f P).
Proof. apply ArithmeticReadbackCostProgram.model_bounded. Qed.
Lemma cost_model_rename P f : rename_formula f (cost_model_f P)=cost_model_f (rename_parameters f P).
Proof. destruct P;unfold cost_model_f,rename_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table rename_formula];rewrite ?ArithmeticReadbackCostProgram.model_rename;reflexivity. Qed.
Lemma cost_model_subst P f : subst_formula f (cost_model_f P)=cost_model_f (subst_parameters f P).
Proof. destruct P;unfold cost_model_f,subst_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table subst_formula];rewrite ?ArithmeticReadbackCostProgram.model_subst;reflexivity. Qed.
Definition normal_capacity_f P:=Le (ArithmeticHeadReadbackEnvelope.limit (seed P)) (normal_bound P).
Lemma normal_capacity_bounded P : bounded (normal_capacity_f P).
Proof. constructor. Qed.
Lemma normal_capacity_rename P f : rename_formula f (normal_capacity_f P)=normal_capacity_f (rename_parameters f P).
Proof. destruct P;unfold normal_capacity_f,rename_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table rename_formula];rewrite ?ArithmeticHeadReadbackEnvelope.limit_rename;reflexivity. Qed.
Lemma normal_capacity_subst P f : subst_formula f (normal_capacity_f P)=normal_capacity_f (subst_parameters f P).
Proof. destruct P;unfold normal_capacity_f,subst_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table subst_formula];rewrite ?ArithmeticHeadReadbackEnvelope.limit_subst;reflexivity. Qed.
Definition trace_capacity_f P:=Le (ArithmeticReadbackTraceBudget.trace_limit (seed P)) (trace_bound P).
Lemma trace_capacity_bounded P : bounded (trace_capacity_f P).
Proof. constructor. Qed.
Lemma trace_capacity_rename P f : rename_formula f (trace_capacity_f P)=trace_capacity_f (rename_parameters f P).
Proof. destruct P;unfold trace_capacity_f,rename_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table rename_formula];rewrite ?ArithmeticReadbackTraceBudget.trace_limit_rename;reflexivity. Qed.
Lemma trace_capacity_subst P f : subst_formula f (trace_capacity_f P)=trace_capacity_f (subst_parameters f P).
Proof. destruct P;unfold trace_capacity_f,subst_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table subst_formula];rewrite ?ArithmeticReadbackTraceBudget.trace_limit_subst;reflexivity. Qed.
Definition cost_capacity_f P:=Le (ArithmeticReadbackTraceBudget.cost_limit (seed P)) (cost_bound P).
Lemma cost_capacity_bounded P : bounded (cost_capacity_f P).
Proof. constructor. Qed.
Lemma cost_capacity_rename P f : rename_formula f (cost_capacity_f P)=cost_capacity_f (rename_parameters f P).
Proof. destruct P;unfold cost_capacity_f,rename_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table rename_formula];rewrite ?ArithmeticReadbackTraceBudget.cost_limit_rename;reflexivity. Qed.
Lemma cost_capacity_subst P f : subst_formula f (cost_capacity_f P)=cost_capacity_f (subst_parameters f P).
Proof. destruct P;unfold cost_capacity_f,subst_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table subst_formula];rewrite ?ArithmeticReadbackTraceBudget.cost_limit_subst;reflexivity. Qed.
Definition scope_capacity_f P:=Le (ArithmeticReadbackScopeBounds.limit (syntax_bound P) (source_normal_bound P)) (target_syntax_bound P).
Lemma scope_capacity_bounded P : bounded (scope_capacity_f P).
Proof. constructor. Qed.
Lemma scope_capacity_rename P f : rename_formula f (scope_capacity_f P)=scope_capacity_f (rename_parameters f P).
Proof. destruct P;unfold scope_capacity_f,rename_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table rename_formula];rewrite ?ArithmeticReadbackScopeBounds.limit_rename;reflexivity. Qed.
Lemma scope_capacity_subst P f : subst_formula f (scope_capacity_f P)=scope_capacity_f (subst_parameters f P).
Proof. destruct P;unfold scope_capacity_f,subst_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table subst_formula];rewrite ?ArithmeticReadbackScopeBounds.limit_subst;reflexivity. Qed.
Definition path_scope_capacity_f P:=Le (ArithmeticReadbackScopeBounds.limit Zero (path_bound P)) (target_syntax_bound P).
Lemma path_scope_capacity_bounded P : bounded (path_scope_capacity_f P).
Proof. constructor. Qed.
Lemma path_scope_capacity_rename P f : rename_formula f (path_scope_capacity_f P)=path_scope_capacity_f (rename_parameters f P).
Proof. destruct P;unfold path_scope_capacity_f,rename_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table rename_formula];rewrite ?ArithmeticReadbackScopeBounds.limit_rename;reflexivity. Qed.
Lemma path_scope_capacity_subst P f : subst_formula f (path_scope_capacity_f P)=path_scope_capacity_f (subst_parameters f P).
Proof. destruct P;unfold path_scope_capacity_f,subst_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table subst_formula];rewrite ?ArithmeticReadbackScopeBounds.limit_subst;reflexivity. Qed.
Definition normal_size_f P:=Le (source_normal_bound P) (seed P).
Lemma normal_size_bounded P : bounded (normal_size_f P).
Proof. constructor. Qed.
Lemma normal_size_rename P f : rename_formula f (normal_size_f P)=normal_size_f (rename_parameters f P).
Proof. destruct P;unfold normal_size_f,rename_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table rename_formula];reflexivity. Qed.
Lemma normal_size_subst P f : subst_formula f (normal_size_f P)=normal_size_f (subst_parameters f P).
Proof. destruct P;unfold normal_size_f,subst_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table subst_formula];reflexivity. Qed.
Definition path_size_f P:=Le (path_bound P) (seed P).
Lemma path_size_bounded P : bounded (path_size_f P).
Proof. constructor. Qed.
Lemma path_size_rename P f : rename_formula f (path_size_f P)=path_size_f (rename_parameters f P).
Proof. destruct P;unfold path_size_f,rename_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table rename_formula];reflexivity. Qed.
Lemma path_size_subst P f : subst_formula f (path_size_f P)=path_size_f (subst_parameters f P).
Proof. destruct P;unfold path_size_f,subst_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table subst_formula];reflexivity. Qed.
Definition standard_size_f P:=Le (standard_bound P) (seed P).
Lemma standard_size_bounded P : bounded (standard_size_f P).
Proof. constructor. Qed.
Lemma standard_size_rename P f : rename_formula f (standard_size_f P)=standard_size_f (rename_parameters f P).
Proof. destruct P;unfold standard_size_f,rename_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table rename_formula];reflexivity. Qed.
Lemma standard_size_subst P f : subst_formula f (standard_size_f P)=standard_size_f (subst_parameters f P).
Proof. destruct P;unfold standard_size_f,subst_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table subst_formula];reflexivity. Qed.
Definition conditions P:=And (syntax_model_f P) (And (target_syntax_model_f P) (And (source_normal_model_f P) (And (normal_model_f P) (And (path_model_f P) (And (lifted_path_model_f P) (And (standard_model_f P) (And (trace_model_f P) (And (cost_model_f P) (And (normal_capacity_f P) (And (trace_capacity_f P) (And (cost_capacity_f P) (And (scope_capacity_f P) (And (path_scope_capacity_f P) (And (normal_size_f P) (And (path_size_f P) (And (standard_size_f P) (Eq Zero Zero))))))))))))))))).
Lemma conditions_bounded P : bounded (conditions P).
Proof. unfold conditions;apply bounded_and;[apply syntax_model_bounded|];apply bounded_and;[apply target_syntax_model_bounded|];apply bounded_and;[apply source_normal_model_bounded|];apply bounded_and;[apply normal_model_bounded|];apply bounded_and;[apply path_model_bounded|];apply bounded_and;[apply lifted_path_model_bounded|];apply bounded_and;[apply standard_model_bounded|];apply bounded_and;[apply trace_model_bounded|];apply bounded_and;[apply cost_model_bounded|];apply bounded_and;[apply normal_capacity_bounded|];apply bounded_and;[apply trace_capacity_bounded|];apply bounded_and;[apply cost_capacity_bounded|];apply bounded_and;[apply scope_capacity_bounded|];apply bounded_and;[apply path_scope_capacity_bounded|];apply bounded_and;[apply normal_size_bounded|];apply bounded_and;[apply path_size_bounded|];apply bounded_and;[apply standard_size_bounded|];constructor. Qed.
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite syntax_model_rename,target_syntax_model_rename,source_normal_model_rename,normal_model_rename,path_model_rename,lifted_path_model_rename,standard_model_rename,trace_model_rename,cost_model_rename,normal_capacity_rename,trace_capacity_rename,cost_capacity_rename,scope_capacity_rename,path_scope_capacity_rename,normal_size_rename,path_size_rename,standard_size_rename;reflexivity. Qed.
Lemma conditions_subst P f : subst_formula f (conditions P)=conditions (subst_parameters f P).
Proof. unfold conditions;cbn [subst_formula];rewrite syntax_model_subst,target_syntax_model_subst,source_normal_model_subst,normal_model_subst,path_model_subst,lifted_path_model_subst,standard_model_subst,trace_model_subst,cost_model_subst,normal_capacity_subst,trace_capacity_subst,cost_capacity_subst,scope_capacity_subst,path_scope_capacity_subst,normal_size_subst,path_size_subst,standard_size_subst;reflexivity. Qed.
Definition syntax_model G P (H:derives G (conditions P)) : derives G (syntax_model_f P).
Proof. exact (and_left _ _ _ H). Defined.
Definition target_syntax_model G P (H:derives G (conditions P)) : derives G (target_syntax_model_f P).
Proof. eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition source_normal_model G P (H:derives G (conditions P)) : derives G (source_normal_model_f P).
Proof. eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition normal_model G P (H:derives G (conditions P)) : derives G (normal_model_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition path_model G P (H:derives G (conditions P)) : derives G (path_model_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition lifted_path_model G P (H:derives G (conditions P)) : derives G (lifted_path_model_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition standard_model G P (H:derives G (conditions P)) : derives G (standard_model_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition trace_model G P (H:derives G (conditions P)) : derives G (trace_model_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition cost_model G P (H:derives G (conditions P)) : derives G (cost_model_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition normal_capacity G P (H:derives G (conditions P)) : derives G (normal_capacity_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition trace_capacity G P (H:derives G (conditions P)) : derives G (trace_capacity_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition cost_capacity G P (H:derives G (conditions P)) : derives G (cost_capacity_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition scope_capacity G P (H:derives G (conditions P)) : derives G (scope_capacity_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition path_scope_capacity G P (H:derives G (conditions P)) : derives G (path_scope_capacity_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition normal_size G P (H:derives G (conditions P)) : derives G (normal_size_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition path_size G P (H:derives G (conditions P)) : derives G (path_size_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition standard_size G P (H:derives G (conditions P)) : derives G (standard_size_f P).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
End ArithmeticStandardTraceSetup.
Print Assumptions ArithmeticStandardTraceSetup.conditions_bounded.
Print Assumptions ArithmeticStandardTraceSetup.trace_model.
