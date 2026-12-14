(** Explicit fixed models and capacities for original readback insertion.
    This record only packages arithmetic terms. Its object-language conditions
    assert the existing least models and numerical bounds, never transport. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticSubstitutionTransportCarrier ArithmeticReadbackScopeBounds.
Module ArithmeticReadbackShiftSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Record parameters:=ReadbackShiftParameters {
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
  out_aux:term
}.
Definition map_parameters (f:term->term) P:=ReadbackShiftParameters (f (src_bound P)) (f (src_original P)) (f (src_aux P)) (f (scope_bound P)) (f (scope_table P)) (f (repl_bound P)) (f (repl_table P)) (f (shift_bound P)) (f (shift_table P)) (f (out_bound P)) (f (out_original P)) (f (out_aux_bound P)) (f (out_aux P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [src_bound src_original src_aux scope_bound scope_table repl_bound repl_table shift_bound shift_table out_bound out_original out_aux_bound out_aux];repeat rewrite H;reflexivity. Qed.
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
Definition auxiliary_limit b z:=Add b (Add (query WeakTarget [z;z;z;z])
  (Add (query ReadN [z;z;z;z]) (query ReadA [z;z;z;z]))).
Lemma auxiliary_limit_rename b z f : rename_term f (auxiliary_limit b z)=auxiliary_limit (rename_term f b) (rename_term f z).
Proof. unfold auxiliary_limit,query;cbn [rename_term];rewrite !invoke_rename;reflexivity. Qed.
Lemma auxiliary_limit_subst b z f : subst_term f (auxiliary_limit b z)=auxiliary_limit (subst_term f b) (subst_term f z).
Proof. unfold auxiliary_limit,query;cbn [subst_term];rewrite !invoke_subst;reflexivity. Qed.
Definition conditions P:=
  And (model (src_bound P) (src_original P) (Succ (src_bound P))) (And (ArithmeticNormalizedFacts.model (src_bound P) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))) (And (model (scope_bound P) (scope_table P) (Succ (scope_bound P))) (And (model (repl_bound P) (repl_table P) (Succ (repl_bound P))) (And (model (shift_bound P) (shift_table P) (Succ (shift_bound P))) (And (model (out_bound P) (out_original P) (Succ (out_bound P))) (And (ArithmeticNormalizedFacts.model (out_aux_bound P) (out_original P) (Succ (out_bound P)) (out_aux P) (Succ (out_aux_bound P))) (And (Le (ArithmeticReadbackScopeBounds.limit (src_bound P) (src_bound P)) (scope_bound P)) (And (Le (ArithmeticScopeCarrier.scope_limit (scope_bound P)) (repl_bound P)) (And (Le (ArithmeticShiftEnvelopes.limit (repl_bound P)) (shift_bound P)) (And (Le (ArithmeticSubstitutionTransportCarrier.limit (shift_bound P)) (out_bound P)) (And (Le (auxiliary_limit (src_bound P) (shift_bound P)) (out_aux_bound P)) (Eq Zero Zero)))))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof.
  destruct P;unfold conditions,rename_parameters,map_parameters;cbn [src_bound src_original src_aux scope_bound scope_table repl_bound repl_table shift_bound shift_table out_bound out_original out_aux_bound out_aux rename_formula].
  rewrite !model_rename,!ArithmeticNormalizedFacts.model_rename,ArithmeticReadbackScopeBounds.limit_rename,
    ArithmeticScopeCarrier.scope_limit_rename,ArithmeticShiftEnvelopes.limit_rename,
    ArithmeticSubstitutionTransportCarrier.limit_rename,auxiliary_limit_rename;reflexivity.
Qed.
Definition source_original G P (H:derives G (conditions P)) : derives G (model (src_bound P) (src_original P) (Succ (src_bound P))).
Proof. exact (and_left _ _ _ H). Defined.
Definition source_auxiliary G P (H:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (src_bound P) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))).
Proof. eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition scope_original G P (H:derives G (conditions P)) : derives G (model (scope_bound P) (scope_table P) (Succ (scope_bound P))).
Proof. eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition replacement_original G P (H:derives G (conditions P)) : derives G (model (repl_bound P) (repl_table P) (Succ (repl_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition insertion_original G P (H:derives G (conditions P)) : derives G (model (shift_bound P) (shift_table P) (Succ (shift_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition target_original G P (H:derives G (conditions P)) : derives G (model (out_bound P) (out_original P) (Succ (out_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition target_auxiliary G P (H:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (out_aux_bound P) (out_original P) (Succ (out_bound P)) (out_aux P) (Succ (out_aux_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition scope_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticReadbackScopeBounds.limit (src_bound P) (src_bound P)) (scope_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition replacement_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticScopeCarrier.scope_limit (scope_bound P)) (repl_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition insertion_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticShiftEnvelopes.limit (repl_bound P)) (shift_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition operation_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticSubstitutionTransportCarrier.limit (shift_bound P)) (out_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition auxiliary_capacity G P (H:derives G (conditions P)) : derives G (Le (auxiliary_limit (src_bound P) (shift_bound P)) (out_aux_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
End ArithmeticReadbackShiftSetup.
Print Assumptions ArithmeticReadbackShiftSetup.target_auxiliary.
