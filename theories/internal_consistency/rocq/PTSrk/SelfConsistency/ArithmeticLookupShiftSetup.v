(** Fixed original, scoped, inserted, contextual and final models for
    lookup transport. Conditions contain only literal model and capacity laws. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticSerializationBounds ArithmeticContextInsertionSyntax.
Module ArithmeticLookupShiftSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.

Record parameters:=LookupShiftParameters {
  src_bound:term;
  src_table:term;
  scope_bound:term;
  scope_table:term;
  shift_bound:term;
  shift_table:term;
  context_bound:term;
  context_table:term;
  target_bound:term;
  target_table:term;
  insert_bound:term;
  insert_table:term;
  aux_bound:term;
  aux_table:term
}.
Definition map_parameters (f:term->term) P:=LookupShiftParameters (f (src_bound P)) (f (src_table P)) (f (scope_bound P)) (f (scope_table P)) (f (shift_bound P)) (f (shift_table P)) (f (context_bound P)) (f (context_table P)) (f (target_bound P)) (f (target_table P)) (f (insert_bound P)) (f (insert_table P)) (f (aux_bound P)) (f (aux_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [src_bound src_table scope_bound scope_table shift_bound shift_table context_bound context_table target_bound target_table insert_bound insert_table aux_bound aux_table];repeat rewrite H;reflexivity. Qed.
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
Lemma parameters_shift P f : rename_parameters (lift_rename f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (rename_parameters f P).
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply rename_shift. Qed.
Definition target_limit M:=Add (ArithmeticSerializationBounds.limit M)
  (Add (invoke Lookup [M;M;M]) (invoke Shift [M;M;M])).
Lemma target_limit_rename M f : rename_term f (target_limit M)=target_limit (rename_term f M).
Proof. unfold target_limit;cbn [rename_term];rewrite ArithmeticSerializationBounds.limit_rename,!invoke_rename;reflexivity. Qed.
Lemma target_limit_subst M f : subst_term f (target_limit M)=target_limit (subst_term f M).
Proof. unfold target_limit;cbn [subst_term];rewrite ArithmeticSerializationBounds.limit_subst,!invoke_subst;reflexivity. Qed.
Definition conditions P:=
  And (model (src_bound P) (src_table P) (Succ (src_bound P))) (And (model (scope_bound P) (scope_table P) (Succ (scope_bound P))) (And (model (shift_bound P) (shift_table P) (Succ (shift_bound P))) (And (model (context_bound P) (context_table P) (Succ (context_bound P))) (And (model (target_bound P) (target_table P) (Succ (target_bound P))) (And (ArithmeticContextInsertionSyntax.model (insert_bound P) (shift_table P) (Succ (shift_bound P)) (aux_table P) (Succ (aux_bound P)) (insert_table P) (Succ (insert_bound P))) (And (Le (ArithmeticScopeCarrier.scope_limit (src_bound P)) (scope_bound P)) (And (Le (ArithmeticShiftEnvelopes.limit (scope_bound P)) (shift_bound P)) (And (Le (shift_bound P) (context_bound P)) (And (Le (target_limit (context_bound P)) (target_bound P)) (Eq Zero Zero)))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof.
  destruct P;unfold conditions,rename_parameters,map_parameters;cbn [src_bound src_table scope_bound scope_table shift_bound shift_table context_bound context_table target_bound target_table insert_bound insert_table aux_bound aux_table rename_formula].
  rewrite !model_rename,ArithmeticContextInsertionSyntax.model_rename,ArithmeticScopeCarrier.scope_limit_rename,
    ArithmeticShiftEnvelopes.limit_rename,target_limit_rename;reflexivity.
Qed.
Definition source_original G P (H:derives G (conditions P)) : derives G (model (src_bound P) (src_table P) (Succ (src_bound P))).
Proof. exact (and_left _ _ _ H). Defined.
Definition scope_original G P (H:derives G (conditions P)) : derives G (model (scope_bound P) (scope_table P) (Succ (scope_bound P))).
Proof. eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition shift_original G P (H:derives G (conditions P)) : derives G (model (shift_bound P) (shift_table P) (Succ (shift_bound P))).
Proof. eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition context_original G P (H:derives G (conditions P)) : derives G (model (context_bound P) (context_table P) (Succ (context_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition target_original G P (H:derives G (conditions P)) : derives G (model (target_bound P) (target_table P) (Succ (target_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition insertion_model G P (H:derives G (conditions P)) : derives G (ArithmeticContextInsertionSyntax.model (insert_bound P) (shift_table P) (Succ (shift_bound P)) (aux_table P) (Succ (aux_bound P)) (insert_table P) (Succ (insert_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition scope_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticScopeCarrier.scope_limit (src_bound P)) (scope_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition shift_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticShiftEnvelopes.limit (scope_bound P)) (shift_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition context_capacity G P (H:derives G (conditions P)) : derives G (Le (shift_bound P) (context_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition target_capacity G P (H:derives G (conditions P)) : derives G (Le (target_limit (context_bound P)) (target_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
End ArithmeticLookupShiftSetup.
Print Assumptions ArithmeticLookupShiftSetup.insertion_model.
