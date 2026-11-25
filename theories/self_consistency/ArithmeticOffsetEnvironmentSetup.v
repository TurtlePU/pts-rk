(** Fixed source, offset-map and original hereditary models and their explicit numerical covers for environment mapping. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOffsetShiftProgram ArithmeticInterchangeCarrier ArithmeticOffsetShiftCoherenceSetup ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentBounds ArithmeticOffsetShiftEnvelopes ArithmeticOffsetScopeOperations.
Module ArithmeticOffsetEnvironmentSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Record parameters:=OffsetEnvironmentParameters {
 base_bound:term;
 source_bound:term;
 base_table:term;
 source_table:term;
 offset_bound:term;
 completion_bound:term;
 syntax_table:term;
 offset_table:term;
 completion_table:term;
 map_bound:term;
 map_table:term;
 target_bound:term;
 target_table:term
}.
Definition map_parameters (f:term->term) P:=OffsetEnvironmentParameters (f (base_bound P)) (f (source_bound P)) (f (base_table P)) (f (source_table P)) (f (offset_bound P)) (f (completion_bound P)) (f (syntax_table P)) (f (offset_table P)) (f (completion_table P)) (f (map_bound P)) (f (map_table P)) (f (target_bound P)) (f (target_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [base_bound source_bound base_table source_table offset_bound completion_bound syntax_table offset_table completion_table map_bound map_table target_bound target_table];repeat rewrite H;reflexivity. Qed.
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

Definition offset_parameters P:=ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (offset_bound P) (completion_bound P) (syntax_table P) (offset_table P) (completion_table P).
Lemma offset_parameters_map P f : offset_parameters (map_parameters f P)=ArithmeticOffsetShiftCoherenceSetup.map_parameters f (offset_parameters P).
Proof. reflexivity. Qed.
Definition conditions P:=And (ArithmeticOffsetShiftCoherenceSetup.conditions (offset_parameters P))
 ( And (ArithmeticCheckerFacts.model (base_bound P) (base_table P) (Succ (base_bound P)))
 ( And (ArithmeticHereditaryFacts.model (source_bound P) (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)))
 ( And (ArithmeticOffsetEnvironmentProgram.model (map_bound P) (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P)))
 ( And (ArithmeticHereditaryFacts.model (target_bound P) (completion_table P) (Succ (completion_bound P)) (target_table P) (Succ (target_bound P)))
 ( And (Le (ArithmeticOffsetShiftEnvelopes.limit (base_bound P)) (offset_bound P))
 ( And (Le (ArithmeticOffsetScopeOperations.limit (offset_bound P)) (completion_bound P))
 ( And (Le (ArithmeticOffsetEnvironmentBounds.limit (base_bound P) (source_bound P)) (map_bound P))
 (Le (ArithmeticOffsetEnvironmentBounds.limit (base_bound P) (source_bound P)) (target_bound P))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite ArithmeticOffsetShiftCoherenceSetup.conditions_rename,!ArithmeticCheckerFacts.model_rename,!ArithmeticHereditaryFacts.model_rename,ArithmeticOffsetEnvironmentProgram.model_rename,ArithmeticOffsetShiftEnvelopes.limit_rename,ArithmeticOffsetScopeOperations.limit_rename,!ArithmeticOffsetEnvironmentBounds.limit_rename;reflexivity. Qed.
Definition coherence G P (H:derives G (conditions P)) : derives G (ArithmeticOffsetShiftCoherenceSetup.conditions (offset_parameters P)).
Proof. eapply and_left;exact H. Defined.
Definition base_model G P (H:derives G (conditions P)) : derives G (ArithmeticCheckerFacts.model (base_bound P) (base_table P) (Succ (base_bound P))).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition source_model G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (source_bound P) (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;exact H. Defined.
Definition mapping_model G P (H:derives G (conditions P)) : derives G (ArithmeticOffsetEnvironmentProgram.model (map_bound P) (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition target_model G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (target_bound P) (completion_table P) (Succ (completion_bound P)) (target_table P) (Succ (target_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition offset_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticOffsetShiftEnvelopes.limit (base_bound P)) (offset_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition scope_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticOffsetScopeOperations.limit (offset_bound P)) (completion_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition map_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticOffsetEnvironmentBounds.limit (base_bound P) (source_bound P)) (map_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition target_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticOffsetEnvironmentBounds.limit (base_bound P) (source_bound P)) (target_bound P)).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
End ArithmeticOffsetEnvironmentSetup.
Print Assumptions ArithmeticOffsetEnvironmentSetup.conditions_rename.
