(** Four actual finite models; no application-lifting assertion is a premise. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticOrderDeductions ArithmeticNormalizedFacts ArithmeticNeutralTraceSetup ArithmeticHeadPathProgram
 ArithmeticHeadApplicationParameters ArithmeticHeadApplicationBounds.
Module ArithmeticHeadApplicationSetup.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticHeadApplicationParameters.ArithmeticHeadApplicationParameters
 ArithmeticHeadApplicationBounds.ArithmeticHeadApplicationBounds.
Definition normal_model_f P:=ArithmeticNormalizedFacts.model (source_bound P) (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)).
Lemma normal_model_bounded P : bounded (normal_model_f P).
Proof. apply ArithmeticNeutralTraceSetup.normalized_bounded. Qed.
Lemma normal_model_rename P f : rename_formula f (normal_model_f P)=normal_model_f (rename_parameters f P).
Proof. unfold normal_model_f;rewrite ArithmeticNormalizedFacts.model_rename;cbn [rename_term];rewrite ?limit_rename;reflexivity. Qed.
Lemma normal_model_subst P f : subst_formula f (normal_model_f P)=normal_model_f (subst_parameters f P).
Proof. unfold normal_model_f;rewrite ArithmeticNeutralTraceSetup.normalized_subst;cbn [subst_term];rewrite ?limit_subst;reflexivity. Qed.
Definition path_model_f P:=ArithmeticHeadPathProgram.model (path_bound P) (source_table P) (Succ (source_bound P)) (path_table P).
Lemma path_model_bounded P : bounded (path_model_f P).
Proof. apply ArithmeticHeadPathProgram.model_bounded. Qed.
Lemma path_model_rename P f : rename_formula f (path_model_f P)=path_model_f (rename_parameters f P).
Proof. unfold path_model_f;rewrite ArithmeticHeadPathProgram.model_rename;cbn [rename_term];rewrite ?limit_rename;reflexivity. Qed.
Lemma path_model_subst P f : subst_formula f (path_model_f P)=path_model_f (subst_parameters f P).
Proof. unfold path_model_f;rewrite ArithmeticHeadPathProgram.model_subst;cbn [subst_term];rewrite ?limit_subst;reflexivity. Qed.
Definition target_normal_model_f P:=ArithmeticNormalizedFacts.model (limit P) (base_table P) (Succ (base_bound P)) (target_normal_table P) (Succ (limit P)).
Lemma target_normal_model_bounded P : bounded (target_normal_model_f P).
Proof. apply ArithmeticNeutralTraceSetup.normalized_bounded. Qed.
Lemma target_normal_model_rename P f : rename_formula f (target_normal_model_f P)=target_normal_model_f (rename_parameters f P).
Proof. unfold target_normal_model_f;rewrite ArithmeticNormalizedFacts.model_rename;cbn [rename_term];rewrite ?limit_rename;reflexivity. Qed.
Lemma target_normal_model_subst P f : subst_formula f (target_normal_model_f P)=target_normal_model_f (subst_parameters f P).
Proof. unfold target_normal_model_f;rewrite ArithmeticNeutralTraceSetup.normalized_subst;cbn [subst_term];rewrite ?limit_subst;reflexivity. Qed.
Definition target_path_model_f P:=ArithmeticHeadPathProgram.model (limit P) (target_normal_table P) (Succ (limit P)) (target_path_table P).
Lemma target_path_model_bounded P : bounded (target_path_model_f P).
Proof. apply ArithmeticHeadPathProgram.model_bounded. Qed.
Lemma target_path_model_rename P f : rename_formula f (target_path_model_f P)=target_path_model_f (rename_parameters f P).
Proof. unfold target_path_model_f;rewrite ArithmeticHeadPathProgram.model_rename;cbn [rename_term];rewrite ?limit_rename;reflexivity. Qed.
Lemma target_path_model_subst P f : subst_formula f (target_path_model_f P)=target_path_model_f (subst_parameters f P).
Proof. unfold target_path_model_f;rewrite ArithmeticHeadPathProgram.model_subst;cbn [subst_term];rewrite ?limit_subst;reflexivity. Qed.
Definition conditions P:=(And (normal_model_f P) (And (path_model_f P) (And (target_normal_model_f P) (And (target_path_model_f P) (Eq Zero Zero))))).
Lemma conditions_bounded P : bounded (conditions P).
Proof. unfold conditions;apply bounded_and;[apply normal_model_bounded|];apply bounded_and;[apply path_model_bounded|];apply bounded_and;[apply target_normal_model_bounded|];apply bounded_and;[apply target_path_model_bounded|];constructor. Qed.
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite normal_model_rename,path_model_rename,target_normal_model_rename,target_path_model_rename;reflexivity. Qed.
Lemma conditions_subst P f : subst_formula f (conditions P)=conditions (subst_parameters f P).
Proof. unfold conditions;cbn [subst_formula];rewrite normal_model_subst,path_model_subst,target_normal_model_subst,target_path_model_subst;reflexivity. Qed.
Definition normal_model G P (HM:derives G (conditions P)) : derives G (normal_model_f P).
Proof. eapply and_left;exact HM. Defined.
Definition path_model G P (HM:derives G (conditions P)) : derives G (path_model_f P).
Proof. eapply and_left;eapply and_right;exact HM. Defined.
Definition target_normal_model G P (HM:derives G (conditions P)) : derives G (target_normal_model_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HM. Defined.
Definition target_path_model G P (HM:derives G (conditions P)) : derives G (target_path_model_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
End ArithmeticHeadApplicationSetup.
Print Assumptions ArithmeticHeadApplicationSetup.conditions_bounded.
