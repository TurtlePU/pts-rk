(** Arithmetic terms for insertion of counted standard reductions. No transport or normalization assertion is packaged. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticReadbackShiftSetup ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticHeadPathShiftBounds ArithmeticReadbackScopeBounds.
Module ArithmeticStandardShiftSetup.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup.
Record parameters:=StandardShiftParameters {
  src_bound:term;
  src_original:term;
  src_aux:term;
  scope_bound:term;
  scope_table:term;
  repl_bound:term;
  repl_table:term;
  shift_bound:term;
  shift_table:term;
  out_bound:term;
  out_original:term;
  out_aux_bound:term;
  out_aux:term;
  old_path_bound:term;
  old_path_table:term;
  old_standard_bound:term;
  old_standard_table:term;
  new_path_bound:term;
  new_path_table:term;
  new_standard_bound:term;
  new_standard_table:term
}.
Definition map_parameters (f:term->term) P:=StandardShiftParameters (f (src_bound P)) (f (src_original P)) (f (src_aux P)) (f (scope_bound P)) (f (scope_table P)) (f (repl_bound P)) (f (repl_table P)) (f (shift_bound P)) (f (shift_table P)) (f (out_bound P)) (f (out_original P)) (f (out_aux_bound P)) (f (out_aux P)) (f (old_path_bound P)) (f (old_path_table P)) (f (old_standard_bound P)) (f (old_standard_table P)) (f (new_path_bound P)) (f (new_path_table P)) (f (new_standard_bound P)) (f (new_standard_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [src_bound src_original src_aux scope_bound scope_table repl_bound repl_table shift_bound shift_table out_bound out_original out_aux_bound out_aux old_path_bound old_path_table old_standard_bound old_standard_table new_path_bound new_path_table new_standard_bound new_standard_table];repeat rewrite H;reflexivity. Qed.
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
Definition insertion P:=ArithmeticReadbackShiftSetup.ReadbackShiftParameters (src_bound P) (src_original P) (src_aux P) (scope_bound P) (scope_table P) (repl_bound P) (repl_table P) (shift_bound P) (shift_table P) (out_bound P) (out_original P) (out_aux_bound P) (out_aux P).
Lemma insertion_rename P f : insertion (rename_parameters f P)=ArithmeticReadbackShiftSetup.rename_parameters f (insertion P).
Proof. reflexivity. Qed.
Lemma insertion_subst P f : insertion (subst_parameters f P)=ArithmeticReadbackShiftSetup.subst_parameters f (insertion P).
Proof. reflexivity. Qed.
Definition insertion_conditions_f P:=ArithmeticReadbackShiftSetup.conditions (insertion P).
Lemma insertion_conditions_rename P f : rename_formula f (insertion_conditions_f P)=insertion_conditions_f (rename_parameters f P).
Proof. unfold insertion_conditions_f;cbn [rename_formula];rewrite ArithmeticReadbackShiftSetup.conditions_rename;reflexivity. Qed.
Definition source_path_f P:=ArithmeticHeadPathProgram.model (old_path_bound P) (src_aux P) (Succ (src_bound P)) (old_path_table P).
Lemma source_path_rename P f : rename_formula f (source_path_f P)=source_path_f (rename_parameters f P).
Proof. unfold source_path_f;cbn [rename_formula];rewrite ArithmeticHeadPathProgram.model_rename;reflexivity. Qed.
Definition source_standard_f P:=ArithmeticStandardProgram.model (old_standard_bound P) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P).
Lemma source_standard_rename P f : rename_formula f (source_standard_f P)=source_standard_f (rename_parameters f P).
Proof. unfold source_standard_f;cbn [rename_formula];rewrite ArithmeticStandardProgram.model_rename;reflexivity. Qed.
Definition target_path_f P:=ArithmeticHeadPathProgram.model (new_path_bound P) (out_aux P) (Succ (out_aux_bound P)) (new_path_table P).
Lemma target_path_rename P f : rename_formula f (target_path_f P)=target_path_f (rename_parameters f P).
Proof. unfold target_path_f;cbn [rename_formula];rewrite ArithmeticHeadPathProgram.model_rename;reflexivity. Qed.
Definition target_standard_f P:=ArithmeticStandardProgram.model (new_standard_bound P) (new_path_table P) (Succ (new_path_bound P)) (new_standard_table P).
Lemma target_standard_rename P f : rename_formula f (target_standard_f P)=target_standard_f (rename_parameters f P).
Proof. unfold target_standard_f;cbn [rename_formula];rewrite ArithmeticStandardProgram.model_rename;reflexivity. Qed.
Definition path_capacity_f P:=Le (ArithmeticHeadPathShiftBounds.limit (insertion P) (old_path_bound P)) (new_path_bound P).
Lemma path_capacity_rename P f : rename_formula f (path_capacity_f P)=path_capacity_f (rename_parameters f P).
Proof. unfold path_capacity_f;cbn [rename_formula];rewrite ArithmeticHeadPathShiftBounds.limit_rename;reflexivity. Qed.
Definition standard_capacity_f P:=Le (ArithmeticHeadPathShiftBounds.limit (insertion P) (old_standard_bound P)) (new_standard_bound P).
Lemma standard_capacity_rename P f : rename_formula f (standard_capacity_f P)=standard_capacity_f (rename_parameters f P).
Proof. unfold standard_capacity_f;cbn [rename_formula];rewrite ArithmeticHeadPathShiftBounds.limit_rename;reflexivity. Qed.
Definition scope_capacity_f P:=Le (ArithmeticReadbackScopeBounds.limit Zero (old_path_bound P)) (scope_bound P).
Lemma scope_capacity_rename P f : rename_formula f (scope_capacity_f P)=scope_capacity_f (rename_parameters f P).
Proof. unfold scope_capacity_f;cbn [rename_formula];rewrite ArithmeticReadbackScopeBounds.limit_rename;reflexivity. Qed.
Definition conditions P:=(And (insertion_conditions_f P) (And (source_path_f P) (And (source_standard_f P) (And (target_path_f P) (And (target_standard_f P) (And (path_capacity_f P) (And (standard_capacity_f P) (And (scope_capacity_f P) (Eq Zero Zero))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite insertion_conditions_rename,source_path_rename,source_standard_rename,target_path_rename,target_standard_rename,path_capacity_rename,standard_capacity_rename,scope_capacity_rename;reflexivity. Qed.
Definition insertion_conditions G P (HM:derives G (conditions P)) : derives G (insertion_conditions_f P).
Proof. eapply and_left;exact HM. Defined.
Definition source_path G P (HM:derives G (conditions P)) : derives G (source_path_f P).
Proof. eapply and_left;eapply and_right;exact HM. Defined.
Definition source_standard G P (HM:derives G (conditions P)) : derives G (source_standard_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HM. Defined.
Definition target_path G P (HM:derives G (conditions P)) : derives G (target_path_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition target_standard G P (HM:derives G (conditions P)) : derives G (target_standard_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition path_capacity G P (HM:derives G (conditions P)) : derives G (path_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition standard_capacity G P (HM:derives G (conditions P)) : derives G (standard_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition scope_capacity G P (HM:derives G (conditions P)) : derives G (scope_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
End ArithmeticStandardShiftSetup.
Print Assumptions ArithmeticStandardShiftSetup.insertion_conditions.
