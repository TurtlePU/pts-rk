(** A code budget on the EXISTING direct-offset-plus-prefix representation.
    Only the bounded arithmetic induction predicate is new. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticClauseFormula ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax
 ArithmeticEnvironmentLiftBudget.
Module ArithmeticIteratedEnvironmentCodeSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup
 ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax
 ArithmeticEnvironmentLiftBudget.ArithmeticEnvironmentLiftBudget.
Definition row P e E d H:=Imp (represented P d E H) (result e d H).
Definition at_depth P e E d:=BAll (append_bound P)
 (row (rename_parameters S P) (shift_term e) (shift_term E) (shift_term d) (Var 0)).
Definition property P e E:=Imp (Le (Var 0) (shift_term (base_bound P)))
 (at_depth (rename_parameters S P) (shift_term e) (shift_term E) (Var 0)).
Lemma row_bounded P e E d H : bounded (row P e E d H).
Proof. apply bounded_imp;[apply represented_bounded|constructor]. Qed.
Lemma at_bounded P e E d : bounded (at_depth P e E d).
Proof. apply bounded_all,row_bounded. Qed.
Lemma property_bounded P e E : bounded (property P e E).
Proof. apply bounded_imp;[constructor|apply at_bounded]. Qed.
Lemma row_rename P e E d H f : rename_formula f (row P e E d H)=row
 (rename_parameters f P) (rename_term f e) (rename_term f E) (rename_term f d) (rename_term f H).
Proof. unfold row;cbn [rename_formula];rewrite represented_rename,result_rename;reflexivity. Qed.
Lemma row_subst P e E d H f : subst_formula f (row P e E d H)=row
 (subst_parameters f P) (subst_term f e) (subst_term f E) (subst_term f d) (subst_term f H).
Proof. unfold row;cbn [subst_formula];rewrite represented_subst,result_subst;reflexivity. Qed.
Lemma at_rename P e E d f : rename_formula f (at_depth P e E d)=at_depth
 (rename_parameters f P) (rename_term f e) (rename_term f E) (rename_term f d).
Proof. unfold at_depth,BAll;cbn [rename_formula];rewrite row_rename,!rename_shift,parameters_shift;reflexivity. Qed.
Lemma at_subst P e E d f : subst_formula f (at_depth P e E d)=at_depth
 (subst_parameters f P) (subst_term f e) (subst_term f E) (subst_term f d).
Proof. unfold at_depth,BAll;cbn [subst_formula];rewrite row_subst,!lift_shift,parameters_lift;reflexivity. Qed.
Lemma property_inst P e E d : inst d (property P e E)=Imp (Le d (base_bound P)) (at_depth P e E d).
Proof. unfold property,inst;cbn [subst_formula subst_term replace_zero];rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_next P e E : subst_formula next_subst (property P e E)=
 Imp (Le (Succ (Var 0)) (shift_term (base_bound P)))
 (at_depth (rename_parameters S P) (shift_term e) (shift_term E) (Succ (Var 0))).
Proof.
 unfold property;cbn [subst_formula];rewrite at_subst,!next_shift;cbn [subst_term next_subst].
 f_equal;f_equal;unfold subst_parameters,rename_parameters;rewrite map_parameters_compose;
 apply map_parameters_ext;intro t;apply next_shift.
Qed.
Definition use_at G P e E d H (HA:derives G (at_depth P e E d))
 (BH:derives G (Le H (append_bound P))) (HR:derives G (represented P d E H)) : derives G (result e d H).
Proof.
 pose proof (all_elim G _ H HA) as X;unfold inst in X;cbn [subst_formula] in X;
 rewrite row_subst,parameters_inst in X;cbn [subst_term replace_zero] in X;rewrite !instantiate_shift_term in X.
 exact (imp_elim _ _ _ (imp_elim _ _ _ X BH) HR).
Defined.
End ArithmeticIteratedEnvironmentCodeSyntax.
Print Assumptions ArithmeticIteratedEnvironmentCodeSyntax.use_at.
