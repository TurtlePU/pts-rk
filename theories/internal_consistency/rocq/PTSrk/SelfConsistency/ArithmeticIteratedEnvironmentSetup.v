(** Fixed models for full binder lifts, using independent offset-map and append carriers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOffsetShiftProgram ArithmeticInterchangeCarrier ArithmeticOffsetShiftCoherenceSetup ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentBounds ArithmeticOffsetShiftEnvelopes ArithmeticOffsetScopeOperations ArithmeticContextInsertionBounds ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendShiftSyntax ArithmeticVariableEnvironmentProgram ArithmeticVariableListBounds.
Module ArithmeticIteratedEnvironmentSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Record parameters:=IteratedEnvironmentParameters {
 base_bound:term;
 source_bound:term;
 base_table:term;
 source_table:term;
 offset_bound:term;
 syntax_table:term;
 offset_table:term;
 completion_bound:term;
 completion_table:term;
 completion_worker:term;
 map_bound:term;
 map_table:term;
 append_bound:term;
 append_table:term;
 target_bound:term;
 target_table:term;
 identity_table:term
}.
Definition map_parameters (f:term->term) P:=IteratedEnvironmentParameters (f (base_bound P)) (f (source_bound P)) (f (base_table P)) (f (source_table P)) (f (offset_bound P)) (f (syntax_table P)) (f (offset_table P)) (f (completion_bound P)) (f (completion_table P)) (f (completion_worker P)) (f (map_bound P)) (f (map_table P)) (f (append_bound P)) (f (append_table P)) (f (target_bound P)) (f (target_table P)) (f (identity_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [base_bound source_bound base_table source_table offset_bound syntax_table offset_table completion_bound completion_table completion_worker map_bound map_table append_bound append_table target_bound target_table identity_table];repeat rewrite H;reflexivity. Qed.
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

Definition offset_parameters P:=ArithmeticOffsetEnvironmentSetup.OffsetEnvironmentParameters
 (base_bound P) (source_bound P) (base_table P) (source_table P) (offset_bound P) (completion_bound P)
 (syntax_table P) (offset_table P) (completion_table P) (map_bound P) (map_table P) (completion_bound P) (completion_worker P).
Definition append_parameters P:=ArithmeticEnvironmentAppendSetup.EnvironmentAppendParameters
 (completion_bound P) (completion_bound P) (completion_table P) (completion_worker P) (completion_bound P) (completion_table P)
 (target_bound P) (target_table P) (append_bound P) (append_table P) Zero Zero.
Definition identity_limit P:=ArithmeticVariableListBounds.limit (Add (source_bound P) (base_bound P)).
Lemma identity_limit_rename P f : rename_term f (identity_limit P)=identity_limit (rename_parameters f P).
Proof. unfold identity_limit;rewrite ArithmeticVariableListBounds.limit_rename;reflexivity. Qed.
Lemma offset_parameters_rename P f : offset_parameters (rename_parameters f P)=ArithmeticOffsetEnvironmentSetup.rename_parameters f (offset_parameters P).
Proof. reflexivity. Qed.
Lemma offset_parameters_subst P f : offset_parameters (subst_parameters f P)=ArithmeticOffsetEnvironmentSetup.subst_parameters f (offset_parameters P).
Proof. reflexivity. Qed.
Lemma append_parameters_rename P f : append_parameters (rename_parameters f P)=ArithmeticEnvironmentAppendSetup.rename_parameters f (append_parameters P).
Proof. reflexivity. Qed.
Lemma append_parameters_subst P f : append_parameters (subst_parameters f P)=ArithmeticEnvironmentAppendSetup.subst_parameters f (append_parameters P).
Proof. reflexivity. Qed.
Definition conditions P:=And (ArithmeticOffsetEnvironmentSetup.conditions (offset_parameters P))
 ( And (ArithmeticOffsetEnvironmentCoherenceSyntax.cover (offset_parameters P))
 ( And (ArithmeticHereditaryFacts.model (target_bound P) (completion_table P) (Succ (completion_bound P)) (target_table P) (Succ (target_bound P)))
 ( And (ArithmeticOffsetEnvironmentProgram.model (append_bound P) Zero Zero (append_table P) (Succ (append_bound P)))
 ( And (Le (completion_bound P) (target_bound P))
 ( And (Le (ArithmeticEnvironmentAppendSetup.limit (completion_bound P)) (append_bound P))
 ( And (Le (ArithmeticEnvironmentAppendSetup.limit (completion_bound P)) (target_bound P))
 ( And (ArithmeticEnvironmentAppendShiftSyntax.cover (append_parameters P))
 ( And (ArithmeticVariableEnvironmentProgram.model (completion_bound P) (completion_table P) (Succ (completion_bound P)) (identity_table P) (Succ (completion_bound P)))
 (Le (identity_limit P) (completion_bound P)))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite ArithmeticOffsetEnvironmentSetup.conditions_rename,ArithmeticOffsetEnvironmentCoherenceSyntax.cover_rename,
 ArithmeticHereditaryFacts.model_rename,ArithmeticOffsetEnvironmentProgram.model_rename,!ArithmeticEnvironmentAppendSetup.limit_rename,ArithmeticEnvironmentAppendShiftSyntax.cover_rename,
 ArithmeticVariableEnvironmentProgram.model_rename,identity_limit_rename;reflexivity. Qed.
Definition offset_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticOffsetEnvironmentSetup.conditions (offset_parameters P)).
Proof. eapply and_left;exact H. Defined.
Definition offset_shift_cover G P (H:derives G (conditions P)) : derives G (ArithmeticOffsetEnvironmentCoherenceSyntax.cover (offset_parameters P)).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition target_model G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (target_bound P) (completion_table P) (Succ (completion_bound P)) (target_table P) (Succ (target_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;exact H. Defined.
Definition append_model G P (H:derives G (conditions P)) : derives G (ArithmeticOffsetEnvironmentProgram.model (append_bound P) Zero Zero (append_table P) (Succ (append_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition worker_cover G P (H:derives G (conditions P)) : derives G (Le (completion_bound P) (target_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition append_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticEnvironmentAppendSetup.limit (completion_bound P)) (append_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition append_scope_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticEnvironmentAppendSetup.limit (completion_bound P)) (target_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition append_shift_cover G P (H:derives G (conditions P)) : derives G (ArithmeticEnvironmentAppendShiftSyntax.cover (append_parameters P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition identity_model G P (H:derives G (conditions P)) : derives G (ArithmeticVariableEnvironmentProgram.model (completion_bound P) (completion_table P) (Succ (completion_bound P)) (identity_table P) (Succ (completion_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition identity_cover G P (H:derives G (conditions P)) : derives G (Le (identity_limit P) (completion_bound P)).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition original_model G P (H:derives G (conditions P)) : derives G (ArithmeticCheckerFacts.model (completion_bound P) (completion_table P) (Succ (completion_bound P))).
Proof. exact (ArithmeticOffsetShiftCoherenceSetup.completion_model G _ (ArithmeticOffsetEnvironmentSetup.coherence G _ (offset_conditions G P H))). Defined.
Definition worker_model G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (completion_bound P) (completion_table P) (Succ (completion_bound P)) (completion_worker P) (Succ (completion_bound P))).
Proof. exact (ArithmeticOffsetEnvironmentSetup.target_model G _ (offset_conditions G P H)). Defined.
Definition append_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticEnvironmentAppendSetup.conditions (append_parameters P)).
Proof.
 apply and_intro;[exact (original_model G P H)|].
 apply and_intro;[exact (worker_model G P H)|].
 apply and_intro;[exact (original_model G P H)|].
 apply and_intro;[exact (target_model G P H)|].
 apply and_intro;[exact (append_model G P H)|].
 apply and_intro;[apply ArithmeticOrderDeductions.ArithmeticOrderDeductions.reflexive|].
 apply and_intro;[exact (worker_cover G P H)|].
 apply and_intro;[exact (append_cover G P H)|exact (append_scope_cover G P H)].
Defined.
End ArithmeticIteratedEnvironmentSetup.
Print Assumptions ArithmeticIteratedEnvironmentSetup.append_conditions.
