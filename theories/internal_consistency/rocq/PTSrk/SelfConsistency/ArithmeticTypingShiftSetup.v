(** Fixed source, syntax, insertion and output models for the actual joint
    Wf/Typing proof. Every condition is a literal model, finite-base certificate
    or arithmetic capacity; there is no assumed transport or soundness theorem. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticContextInsertionSyntax
  ArithmeticInsertionBaseSyntax ArithmeticReadbackScopeBounds ArithmeticReadbackShiftSetup ArithmeticSubstitutionTransportCarrier
  ArithmeticLookupShiftSetup ArithmeticNormalCallBounds.
Module ArithmeticTypingShiftSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Record parameters:=TypingShiftParameters {
  src_bound:term;
  src_original:term;
  src_aux:term;
  scope_bound:term;
  scope_table:term;
  repl_bound:term;
  repl_table:term;
  lookup_bound:term;
  lookup_table:term;
  shift_bound:term;
  shift_table:term;
  context_bound:term;
  context_table:term;
  out_bound:term;
  out_original:term;
  out_aux_bound:term;
  out_aux:term;
  base_table:term;
  insert_table:term
}.
Definition map_parameters (f:term->term) P:=TypingShiftParameters (f (src_bound P)) (f (src_original P)) (f (src_aux P)) (f (scope_bound P)) (f (scope_table P)) (f (repl_bound P)) (f (repl_table P)) (f (lookup_bound P)) (f (lookup_table P)) (f (shift_bound P)) (f (shift_table P)) (f (context_bound P)) (f (context_table P)) (f (out_bound P)) (f (out_original P)) (f (out_aux_bound P)) (f (out_aux P)) (f (base_table P)) (f (insert_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [src_bound src_original src_aux scope_bound scope_table repl_bound repl_table lookup_bound lookup_table shift_bound shift_table context_bound context_table out_bound out_original out_aux_bound out_aux base_table insert_table];repeat rewrite H;reflexivity. Qed.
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

Definition original_limit z m:=Add (ArithmeticSubstitutionTransportCarrier.limit z) (ArithmeticLookupShiftSetup.target_limit m).
Definition auxiliary_limit b z m w:=Add (ArithmeticReadbackShiftSetup.auxiliary_limit b z)
  (Add w (Add (query Typing [m;m;m;m]) (Add (query Wf [m;m]) (ArithmeticNormalCallBounds.both_head m m)))).
Lemma original_limit_rename z m f : rename_term f (original_limit z m)=original_limit (rename_term f z) (rename_term f m).
Proof. unfold original_limit;cbn [rename_term];rewrite ArithmeticSubstitutionTransportCarrier.limit_rename,ArithmeticLookupShiftSetup.target_limit_rename;reflexivity. Qed.
Lemma auxiliary_limit_rename b z m w f : rename_term f (auxiliary_limit b z m w)=
  auxiliary_limit (rename_term f b) (rename_term f z) (rename_term f m) (rename_term f w).
Proof. unfold auxiliary_limit,query;cbn [rename_term];rewrite ArithmeticReadbackShiftSetup.auxiliary_limit_rename,!invoke_rename,ArithmeticNormalCallBounds.both_rename;reflexivity. Qed.
Definition conditions P:=
  And (model (src_bound P) (src_original P) (Succ (src_bound P))) (And (ArithmeticNormalizedFacts.model (src_bound P) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))) (And (model (scope_bound P) (scope_table P) (Succ (scope_bound P))) (And (model (repl_bound P) (repl_table P) (Succ (repl_bound P))) (And (model (lookup_bound P) (lookup_table P) (Succ (lookup_bound P))) (And (model (shift_bound P) (shift_table P) (Succ (shift_bound P))) (And (model (context_bound P) (context_table P) (Succ (context_bound P))) (And (model (out_bound P) (out_original P) (Succ (out_bound P))) (And (ArithmeticNormalizedFacts.model (out_aux_bound P) (out_original P) (Succ (out_bound P)) (out_aux P) (Succ (out_aux_bound P))) (And (ArithmeticInsertionBaseSyntax.table (repl_bound P) (context_bound P) (context_table P) (out_aux_bound P) (out_aux P) (base_table P)) (And (ArithmeticContextInsertionSyntax.model (context_bound P) (shift_table P) (Succ (shift_bound P)) (base_table P) (Succ (out_aux_bound P)) (insert_table P) (Succ (context_bound P))) (And (Le (ArithmeticReadbackScopeBounds.limit (src_bound P) (src_bound P)) (scope_bound P)) (And (Le (ArithmeticScopeCarrier.scope_limit (scope_bound P)) (repl_bound P)) (And (Le (ArithmeticScopeCarrier.scope_limit (Add (src_bound P) (src_bound P))) (repl_bound P)) (And (Le (ArithmeticScopeCarrier.scope_limit (repl_bound P)) (lookup_bound P)) (And (Le (ArithmeticShiftEnvelopes.limit (lookup_bound P)) (shift_bound P)) (And (Le (shift_bound P) (context_bound P)) (And (Le (ArithmeticContextInsertionBounds.limit (repl_bound P)) (context_bound P)) (And (Le (original_limit (shift_bound P) (context_bound P)) (out_bound P)) (And (Le (auxiliary_limit (src_bound P) (shift_bound P) (context_bound P) (out_bound P)) (out_aux_bound P)) (Eq Zero Zero)))))))))))))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof.
  destruct P;unfold conditions,rename_parameters,map_parameters;cbn [src_bound src_original src_aux scope_bound scope_table repl_bound repl_table lookup_bound lookup_table shift_bound shift_table context_bound context_table out_bound out_original out_aux_bound out_aux base_table insert_table rename_formula].
  rewrite !model_rename,!ArithmeticNormalizedFacts.model_rename,ArithmeticContextInsertionSyntax.model_rename,
    ArithmeticInsertionBaseSyntax.table_rename,ArithmeticReadbackScopeBounds.limit_rename,
    !ArithmeticScopeCarrier.scope_limit_rename,ArithmeticShiftEnvelopes.limit_rename,
    ArithmeticContextInsertionBounds.limit_rename,original_limit_rename,auxiliary_limit_rename;reflexivity.
Qed.
Definition source_original G P (H:derives G (conditions P)) : derives G (model (src_bound P) (src_original P) (Succ (src_bound P))).
Proof. exact (and_left _ _ _ H). Defined.
Definition source_auxiliary G P (H:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (src_bound P) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))).
Proof. eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition scope_original G P (H:derives G (conditions P)) : derives G (model (scope_bound P) (scope_table P) (Succ (scope_bound P))).
Proof. eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition replacement_original G P (H:derives G (conditions P)) : derives G (model (repl_bound P) (repl_table P) (Succ (repl_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition lookup_original G P (H:derives G (conditions P)) : derives G (model (lookup_bound P) (lookup_table P) (Succ (lookup_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition shift_original G P (H:derives G (conditions P)) : derives G (model (shift_bound P) (shift_table P) (Succ (shift_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition context_original G P (H:derives G (conditions P)) : derives G (model (context_bound P) (context_table P) (Succ (context_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition target_original G P (H:derives G (conditions P)) : derives G (model (out_bound P) (out_original P) (Succ (out_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition target_auxiliary G P (H:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (out_aux_bound P) (out_original P) (Succ (out_bound P)) (out_aux P) (Succ (out_aux_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition base_certificate G P (H:derives G (conditions P)) : derives G (ArithmeticInsertionBaseSyntax.table (repl_bound P) (context_bound P) (context_table P) (out_aux_bound P) (out_aux P) (base_table P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition insertion_model G P (H:derives G (conditions P)) : derives G (ArithmeticContextInsertionSyntax.model (context_bound P) (shift_table P) (Succ (shift_bound P)) (base_table P) (Succ (out_aux_bound P)) (insert_table P) (Succ (context_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition scope_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticReadbackScopeBounds.limit (src_bound P) (src_bound P)) (scope_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition replacement_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticScopeCarrier.scope_limit (scope_bound P)) (repl_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition typing_scope_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticScopeCarrier.scope_limit (Add (src_bound P) (src_bound P))) (repl_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition lookup_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticScopeCarrier.scope_limit (repl_bound P)) (lookup_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition shift_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticShiftEnvelopes.limit (lookup_bound P)) (shift_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition shift_context_capacity G P (H:derives G (conditions P)) : derives G (Le (shift_bound P) (context_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition context_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticContextInsertionBounds.limit (repl_bound P)) (context_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition original_capacity G P (H:derives G (conditions P)) : derives G (Le (original_limit (shift_bound P) (context_bound P)) (out_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition auxiliary_capacity G P (H:derives G (conditions P)) : derives G (Le (auxiliary_limit (src_bound P) (shift_bound P) (context_bound P) (out_bound P)) (out_aux_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
End ArithmeticTypingShiftSetup.
Print Assumptions ArithmeticTypingShiftSetup.insertion_model.
Print Assumptions ArithmeticTypingShiftSetup.base_certificate.
