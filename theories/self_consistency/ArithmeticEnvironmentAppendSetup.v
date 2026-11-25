(** Explicit finite models and numerical covers for bounded append; the auxiliary table may be independent of the offset-map table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOffsetShiftProgram ArithmeticInterchangeCarrier ArithmeticOffsetShiftCoherenceSetup ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentBounds ArithmeticOffsetShiftEnvelopes ArithmeticOffsetScopeOperations ArithmeticContextInsertionBounds.
Module ArithmeticEnvironmentAppendSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Record parameters:=EnvironmentAppendParameters {
 base_bound:term;
 source_bound:term;
 base_table:term;
 source_table:term;
 completion_bound:term;
 completion_table:term;
 target_bound:term;
 target_table:term;
 append_bound:term;
 append_table:term;
 external_table:term;
 external_capacity:term
}.
Definition map_parameters (f:term->term) P:=EnvironmentAppendParameters (f (base_bound P)) (f (source_bound P)) (f (base_table P)) (f (source_table P)) (f (completion_bound P)) (f (completion_table P)) (f (target_bound P)) (f (target_table P)) (f (append_bound P)) (f (append_table P)) (f (external_table P)) (f (external_capacity P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [base_bound source_bound base_table source_table completion_bound completion_table target_bound target_table append_bound append_table external_table external_capacity];repeat rewrite H;reflexivity. Qed.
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

Definition seed W:=Add W W.
Definition exponent W I:=ArithmeticContextInsertionBounds.exponent (seed W) I.
Definition limit W:=ArithmeticContextInsertionBounds.limit (seed W).
Lemma exponent_rename W I f : rename_term f (exponent W I)=exponent (rename_term f W) (rename_term f I).
Proof. unfold exponent;rewrite ArithmeticContextInsertionBounds.exponent_rename;reflexivity. Qed.
Lemma exponent_subst W I f : subst_term f (exponent W I)=exponent (subst_term f W) (subst_term f I).
Proof. unfold exponent;rewrite ArithmeticContextInsertionBounds.exponent_subst;reflexivity. Qed.
Lemma limit_rename W f : rename_term f (limit W)=limit (rename_term f W).
Proof. unfold limit;rewrite ArithmeticContextInsertionBounds.limit_rename;reflexivity. Qed.
Lemma limit_subst W f : subst_term f (limit W)=limit (subst_term f W).
Proof. unfold limit;rewrite ArithmeticContextInsertionBounds.limit_subst;reflexivity. Qed.
Definition conditions P:=And (ArithmeticCheckerFacts.model (base_bound P) (base_table P) (Succ (base_bound P)))
 ( And (ArithmeticHereditaryFacts.model (source_bound P) (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)))
 ( And (ArithmeticCheckerFacts.model (completion_bound P) (completion_table P) (Succ (completion_bound P)))
 ( And (ArithmeticHereditaryFacts.model (target_bound P) (completion_table P) (Succ (completion_bound P)) (target_table P) (Succ (target_bound P)))
 ( And (ArithmeticOffsetEnvironmentProgram.model (append_bound P) (external_table P) (external_capacity P) (append_table P) (Succ (append_bound P)))
 ( And (Le (base_bound P) (completion_bound P))
 ( And (Le (source_bound P) (target_bound P))
 ( And (Le (limit (source_bound P)) (append_bound P))
 (Le (limit (source_bound P)) (target_bound P))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite !ArithmeticCheckerFacts.model_rename,!ArithmeticHereditaryFacts.model_rename,ArithmeticOffsetEnvironmentProgram.model_rename,!limit_rename;reflexivity. Qed.
Definition base_model G P (H:derives G (conditions P)) : derives G (ArithmeticCheckerFacts.model (base_bound P) (base_table P) (Succ (base_bound P))).
Proof. eapply and_left;exact H. Defined.
Definition source_model G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (source_bound P) (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P))).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition completion_model G P (H:derives G (conditions P)) : derives G (ArithmeticCheckerFacts.model (completion_bound P) (completion_table P) (Succ (completion_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;exact H. Defined.
Definition target_model G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (target_bound P) (completion_table P) (Succ (completion_bound P)) (target_table P) (Succ (target_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition append_model G P (H:derives G (conditions P)) : derives G (ArithmeticOffsetEnvironmentProgram.model (append_bound P) (external_table P) (external_capacity P) (append_table P) (Succ (append_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition syntax_cover G P (H:derives G (conditions P)) : derives G (Le (base_bound P) (completion_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition worker_cover G P (H:derives G (conditions P)) : derives G (Le (source_bound P) (target_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition append_cover G P (H:derives G (conditions P)) : derives G (Le (limit (source_bound P)) (append_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition target_cover G P (H:derives G (conditions P)) : derives G (Le (limit (source_bound P)) (target_bound P)).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
End ArithmeticEnvironmentAppendSetup.
Print Assumptions ArithmeticEnvironmentAppendSetup.conditions_rename.
