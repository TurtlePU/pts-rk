(** Functionality uses only the original syntax model and actual hereditary
    least model, without normality, typing or successful-output hypotheses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticEnvironmentInsertionProgram ArithmeticEnvironmentLookupShiftConstruction ArithmeticInsertionShiftSyntax.
Module ArithmeticReplaceShiftSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Record parameters:=ReplaceShiftParameters {
  syntax_bound:term;
  worker_bound:term;
  lookup_bound:term;
  insertion_bound:term;
  syntax_table:term;
  worker_table:term;
  lookup_table:term;
  insertion_table:term
}.
Definition map_parameters (f:term->term) P:=ReplaceShiftParameters (f (syntax_bound P)) (f (worker_bound P)) (f (lookup_bound P)) (f (insertion_bound P)) (f (syntax_table P)) (f (worker_table P)) (f (lookup_table P)) (f (insertion_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [syntax_bound worker_bound lookup_bound insertion_bound syntax_table worker_table lookup_table insertion_table];repeat rewrite H;reflexivity. Qed.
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

Definition conditions P:=(And (model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))) (And (ArithmeticHereditaryFacts.model (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))) (And (ArithmeticHereditaryFacts.model (lookup_bound P) (syntax_table P) (Succ (syntax_bound P)) (lookup_table P) (Succ (lookup_bound P))) (And (ArithmeticEnvironmentInsertionProgram.model (insertion_bound P) (insertion_table P) (Succ (insertion_bound P))) (And (Le (syntax_bound P) (worker_bound P)) (And (Le (ArithmeticEnvironmentLookupShiftConstruction.limit (worker_bound P)) (lookup_bound P)) (Le (ArithmeticInsertionShiftSyntax.limit (worker_bound P)) (insertion_bound P)))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite model_rename,!ArithmeticHereditaryFacts.model_rename,ArithmeticEnvironmentInsertionProgram.model_rename,ArithmeticEnvironmentLookupShiftConstruction.limit_rename,ArithmeticInsertionShiftSyntax.limit_rename;reflexivity. Qed.
Definition original_model G P (H:derives G (conditions P)) : derives G (model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))).
Proof. eapply and_left;exact H. Defined.
Definition worker_model G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition lookup_model G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (lookup_bound P) (syntax_table P) (Succ (syntax_bound P)) (lookup_table P) (Succ (lookup_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;exact H. Defined.
Definition insertion_model G P (H:derives G (conditions P)) : derives G (ArithmeticEnvironmentInsertionProgram.model (insertion_bound P) (insertion_table P) (Succ (insertion_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition syntax_in_worker G P (H:derives G (conditions P)) : derives G (Le (syntax_bound P) (worker_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition lookup_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticEnvironmentLookupShiftConstruction.limit (worker_bound P)) (lookup_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition insertion_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticInsertionShiftSyntax.limit (worker_bound P)) (insertion_bound P)).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
End ArithmeticReplaceShiftSetup.
Print Assumptions ArithmeticReplaceShiftSetup.conditions_rename.
