(** Parameters for joint least-relation identity. Every condition is an actual
    model or a numerical head capacity; no hereditary success is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticNormalizedFacts ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentBounds ArithmeticVariableListBounds ArithmeticIdentityWorkerBounds.
Module ArithmeticIdentityReplaceSetup.
Import ArithmeticCallSyntax.ArithmeticCallSyntax ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticVariableEnvironmentBounds.ArithmeticVariableEnvironmentBounds.
Record parameters:=IdentityReplaceParameters {
  syntax_bound:term;
  normal_bound:term;
  worker_bound:term;
  entry_bound:term;
  syntax_table:term;
  normal_table:term;
  source_table:term;
  worker_table:term;
  entry_table:term
}.
Definition map_parameters (f:term->term) P:=IdentityReplaceParameters (f (syntax_bound P)) (f (normal_bound P)) (f (worker_bound P)) (f (entry_bound P)) (f (syntax_table P)) (f (normal_table P)) (f (source_table P)) (f (worker_table P)) (f (entry_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [syntax_bound normal_bound worker_bound entry_bound syntax_table normal_table source_table worker_table entry_table];repeat rewrite H;reflexivity. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;reflexivity. Qed.
Definition rename_parameters f:=map_parameters (rename_term f).
Definition subst_parameters f:=map_parameters (subst_term f).
Definition up_parameters n:=rename_parameters (fun i=>n+i).
Lemma up_parameters_rename n P f : rename_parameters (lift_many n f) (up_parameters n P)=up_parameters n (rename_parameters f P).
Proof. unfold up_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply up_rename. Qed.
Lemma up_parameters_subst n P f : subst_parameters (lifts n f) (up_parameters n P)=up_parameters n (subst_parameters f P).
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lifted_up. Qed.
Lemma parameters_inst P t : subst_parameters (replace_zero t) (rename_parameters Datatypes.S P)=P.
Proof. unfold rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply instantiate_shift_term|apply map_parameters_identity]. Qed.
Lemma parameters_assign n P a : subst_parameters (assign n a) (up_parameters n P)=P.
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply assign_up|apply map_parameters_identity]. Qed.
Lemma parameters_shift P f : rename_parameters (lift_rename f) (rename_parameters Datatypes.S P)=
  rename_parameters Datatypes.S (rename_parameters f P).
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply rename_shift. Qed.

Definition conditions P:=(And (model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))) (And (ArithmeticNormalizedFacts.model (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))) (And (ArithmeticHereditaryFacts.model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P)) (source_table P) (Succ (syntax_bound P))) (And (ArithmeticHereditaryFacts.model (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))) (And (ArithmeticVariableEnvironmentProgram.model (entry_bound P) (syntax_table P) (Succ (syntax_bound P)) (entry_table P) (Succ (entry_bound P))) (And (Le (ArithmeticVariableListBounds.limit (normal_bound P)) (syntax_bound P)) (And (Le (ArithmeticVariableListBounds.limit (syntax_bound P)) (worker_bound P)) (cover (syntax_bound P) (worker_bound P) (entry_bound P))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. destruct P;unfold conditions,rename_parameters,map_parameters;cbn [syntax_bound normal_bound worker_bound entry_bound syntax_table normal_table source_table worker_table entry_table rename_formula];rewrite model_rename,ArithmeticNormalizedFacts.model_rename,!ArithmeticHereditaryFacts.model_rename,ArithmeticVariableEnvironmentProgram.model_rename,cover_rename,!ArithmeticVariableListBounds.limit_rename;reflexivity. Qed.
Definition original_model G P (H:derives G (conditions P)) : derives G (model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))).
Proof. exact (and_left _ _ _ H). Defined.
Definition normal_model G P (H:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))).
Proof. do 1 (eapply and_right in H);exact (and_left _ _ _ H). Defined.
Definition source_model G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P)) (source_table P) (Succ (syntax_bound P))).
Proof. do 2 (eapply and_right in H);exact (and_left _ _ _ H). Defined.
Definition worker_model G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))).
Proof. do 3 (eapply and_right in H);exact (and_left _ _ _ H). Defined.
Definition entry_model G P (H:derives G (conditions P)) : derives G (ArithmeticVariableEnvironmentProgram.model (entry_bound P) (syntax_table P) (Succ (syntax_bound P)) (entry_table P) (Succ (entry_bound P))).
Proof. do 4 (eapply and_right in H);exact (and_left _ _ _ H). Defined.
Definition identity_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticVariableListBounds.limit (normal_bound P)) (syntax_bound P)).
Proof. do 5 (eapply and_right in H);exact (and_left _ _ _ H). Defined.
Definition worker_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticVariableListBounds.limit (syntax_bound P)) (worker_bound P)).
Proof. do 6 (eapply and_right in H);exact (and_left _ _ _ H). Defined.
Definition entry_capacity G P (H:derives G (conditions P)) : derives G (cover (syntax_bound P) (worker_bound P) (entry_bound P)).
Proof. do 7 (eapply and_right in H);exact H. Defined.
End ArithmeticIdentityReplaceSetup.
Print Assumptions ArithmeticIdentityReplaceSetup.conditions_rename.
