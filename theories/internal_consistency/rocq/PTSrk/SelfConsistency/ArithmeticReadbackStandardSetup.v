(** Genuine source and auxiliary models and their polynomial capacities.
    No readback-to-standard or normalization assertion is a model premise. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticNormalizedFacts ArithmeticNeutralTraceSetup ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticReadbackCostProgram ArithmeticStandardBounds ArithmeticReadbackCostOutput ArithmeticReadbackStandardParameters.
Module ArithmeticReadbackStandardSetup.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticReadbackStandardParameters.ArithmeticReadbackStandardParameters.
Definition source_model_f P:=ArithmeticNormalizedFacts.model (source_bound P) (base_table P) (base_width P) (source_table P) (Succ (source_bound P)).
Lemma source_model_bounded P : bounded (source_model_f P).
Proof. apply ArithmeticNeutralTraceSetup.normalized_bounded. Qed.
Lemma source_model_rename P f : rename_formula f (source_model_f P)=source_model_f (rename_parameters f P).
Proof. destruct P;unfold source_model_f,rename_parameters,map_parameters;cbn [source_bound source_table base_table base_width path_bound path_table standard_bound standard_table cost_bound cost_table rename_formula];rewrite ?ArithmeticNormalizedFacts.model_rename;reflexivity. Qed.
Lemma source_model_subst P f : subst_formula f (source_model_f P)=source_model_f (subst_parameters f P).
Proof. destruct P;unfold source_model_f,subst_parameters,map_parameters;cbn [source_bound source_table base_table base_width path_bound path_table standard_bound standard_table cost_bound cost_table subst_formula];rewrite ?ArithmeticNeutralTraceSetup.normalized_subst;reflexivity. Qed.
Definition path_model_f P:=ArithmeticHeadPathProgram.model (path_bound P) (source_table P) (Succ (source_bound P)) (path_table P).
Lemma path_model_bounded P : bounded (path_model_f P).
Proof. apply ArithmeticHeadPathProgram.model_bounded. Qed.
Lemma path_model_rename P f : rename_formula f (path_model_f P)=path_model_f (rename_parameters f P).
Proof. destruct P;unfold path_model_f,rename_parameters,map_parameters;cbn [source_bound source_table base_table base_width path_bound path_table standard_bound standard_table cost_bound cost_table rename_formula];rewrite ?ArithmeticHeadPathProgram.model_rename;reflexivity. Qed.
Lemma path_model_subst P f : subst_formula f (path_model_f P)=path_model_f (subst_parameters f P).
Proof. destruct P;unfold path_model_f,subst_parameters,map_parameters;cbn [source_bound source_table base_table base_width path_bound path_table standard_bound standard_table cost_bound cost_table subst_formula];rewrite ?ArithmeticHeadPathProgram.model_subst;reflexivity. Qed.
Definition standard_model_f P:=ArithmeticStandardProgram.model (standard_bound P) (path_table P) (Succ (path_bound P)) (standard_table P).
Lemma standard_model_bounded P : bounded (standard_model_f P).
Proof. apply ArithmeticStandardProgram.model_bounded. Qed.
Lemma standard_model_rename P f : rename_formula f (standard_model_f P)=standard_model_f (rename_parameters f P).
Proof. destruct P;unfold standard_model_f,rename_parameters,map_parameters;cbn [source_bound source_table base_table base_width path_bound path_table standard_bound standard_table cost_bound cost_table rename_formula];rewrite ?ArithmeticStandardProgram.model_rename;reflexivity. Qed.
Lemma standard_model_subst P f : subst_formula f (standard_model_f P)=standard_model_f (subst_parameters f P).
Proof. destruct P;unfold standard_model_f,subst_parameters,map_parameters;cbn [source_bound source_table base_table base_width path_bound path_table standard_bound standard_table cost_bound cost_table subst_formula];rewrite ?ArithmeticStandardProgram.model_subst;reflexivity. Qed.
Definition cost_model_f P:=ArithmeticReadbackCostProgram.model (cost_bound P) (base_table P) (base_width P) (cost_table P).
Lemma cost_model_bounded P : bounded (cost_model_f P).
Proof. apply ArithmeticReadbackCostProgram.model_bounded. Qed.
Lemma cost_model_rename P f : rename_formula f (cost_model_f P)=cost_model_f (rename_parameters f P).
Proof. destruct P;unfold cost_model_f,rename_parameters,map_parameters;cbn [source_bound source_table base_table base_width path_bound path_table standard_bound standard_table cost_bound cost_table rename_formula];rewrite ?ArithmeticReadbackCostProgram.model_rename;reflexivity. Qed.
Lemma cost_model_subst P f : subst_formula f (cost_model_f P)=cost_model_f (subst_parameters f P).
Proof. destruct P;unfold cost_model_f,subst_parameters,map_parameters;cbn [source_bound source_table base_table base_width path_bound path_table standard_bound standard_table cost_bound cost_table subst_formula];rewrite ?ArithmeticReadbackCostProgram.model_subst;reflexivity. Qed.
Definition path_capacity_f P:=Le (ArithmeticStandardBounds.limit (source_bound P)) (path_bound P).
Lemma path_capacity_bounded P : bounded (path_capacity_f P).
Proof. constructor. Qed.
Lemma path_capacity_rename P f : rename_formula f (path_capacity_f P)=path_capacity_f (rename_parameters f P).
Proof. destruct P;unfold path_capacity_f,rename_parameters,map_parameters;cbn [source_bound source_table base_table base_width path_bound path_table standard_bound standard_table cost_bound cost_table rename_formula];rewrite ?ArithmeticStandardBounds.limit_rename;reflexivity. Qed.
Lemma path_capacity_subst P f : subst_formula f (path_capacity_f P)=path_capacity_f (subst_parameters f P).
Proof. destruct P;unfold path_capacity_f,subst_parameters,map_parameters;cbn [source_bound source_table base_table base_width path_bound path_table standard_bound standard_table cost_bound cost_table subst_formula];rewrite ?ArithmeticStandardBounds.limit_subst;reflexivity. Qed.
Definition standard_capacity_f P:=Le (ArithmeticStandardBounds.limit (source_bound P)) (standard_bound P).
Lemma standard_capacity_bounded P : bounded (standard_capacity_f P).
Proof. constructor. Qed.
Lemma standard_capacity_rename P f : rename_formula f (standard_capacity_f P)=standard_capacity_f (rename_parameters f P).
Proof. destruct P;unfold standard_capacity_f,rename_parameters,map_parameters;cbn [source_bound source_table base_table base_width path_bound path_table standard_bound standard_table cost_bound cost_table rename_formula];rewrite ?ArithmeticStandardBounds.limit_rename;reflexivity. Qed.
Lemma standard_capacity_subst P f : subst_formula f (standard_capacity_f P)=standard_capacity_f (subst_parameters f P).
Proof. destruct P;unfold standard_capacity_f,subst_parameters,map_parameters;cbn [source_bound source_table base_table base_width path_bound path_table standard_bound standard_table cost_bound cost_table subst_formula];rewrite ?ArithmeticStandardBounds.limit_subst;reflexivity. Qed.
Definition cost_capacity_f P:=Le (ArithmeticReadbackCostOutput.limit (source_bound P)) (cost_bound P).
Lemma cost_capacity_bounded P : bounded (cost_capacity_f P).
Proof. constructor. Qed.
Lemma cost_capacity_rename P f : rename_formula f (cost_capacity_f P)=cost_capacity_f (rename_parameters f P).
Proof. destruct P;unfold cost_capacity_f,rename_parameters,map_parameters;cbn [source_bound source_table base_table base_width path_bound path_table standard_bound standard_table cost_bound cost_table rename_formula];rewrite ?ArithmeticReadbackCostOutput.limit_rename;reflexivity. Qed.
Lemma cost_capacity_subst P f : subst_formula f (cost_capacity_f P)=cost_capacity_f (subst_parameters f P).
Proof. destruct P;unfold cost_capacity_f,subst_parameters,map_parameters;cbn [source_bound source_table base_table base_width path_bound path_table standard_bound standard_table cost_bound cost_table subst_formula];rewrite ?ArithmeticReadbackCostOutput.limit_subst;reflexivity. Qed.
Definition conditions P:=And (source_model_f P) (And (path_model_f P) (And (standard_model_f P) (And (cost_model_f P) (And (path_capacity_f P) (And (standard_capacity_f P) (And (cost_capacity_f P) (Eq Zero Zero))))))).
Lemma conditions_bounded P : bounded (conditions P).
Proof. unfold conditions;apply bounded_and;[apply source_model_bounded|];apply bounded_and;[apply path_model_bounded|];apply bounded_and;[apply standard_model_bounded|];apply bounded_and;[apply cost_model_bounded|];apply bounded_and;[apply path_capacity_bounded|];apply bounded_and;[apply standard_capacity_bounded|];apply bounded_and;[apply cost_capacity_bounded|];constructor. Qed.
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite source_model_rename,path_model_rename,standard_model_rename,cost_model_rename,path_capacity_rename,standard_capacity_rename,cost_capacity_rename;reflexivity. Qed.
Lemma conditions_subst P f : subst_formula f (conditions P)=conditions (subst_parameters f P).
Proof. unfold conditions;cbn [subst_formula];rewrite source_model_subst,path_model_subst,standard_model_subst,cost_model_subst,path_capacity_subst,standard_capacity_subst,cost_capacity_subst;reflexivity. Qed.
Definition source_model G P (HM:derives G (conditions P)) : derives G (source_model_f P).
Proof. eapply and_left;exact HM. Defined.
Definition path_model G P (HM:derives G (conditions P)) : derives G (path_model_f P).
Proof. eapply and_left;eapply and_right;exact HM. Defined.
Definition standard_model G P (HM:derives G (conditions P)) : derives G (standard_model_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HM. Defined.
Definition cost_model G P (HM:derives G (conditions P)) : derives G (cost_model_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition path_capacity G P (HM:derives G (conditions P)) : derives G (path_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition standard_capacity G P (HM:derives G (conditions P)) : derives G (standard_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition cost_capacity G P (HM:derives G (conditions P)) : derives G (cost_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
End ArithmeticReadbackStandardSetup.
Print Assumptions ArithmeticReadbackStandardSetup.conditions_bounded.
