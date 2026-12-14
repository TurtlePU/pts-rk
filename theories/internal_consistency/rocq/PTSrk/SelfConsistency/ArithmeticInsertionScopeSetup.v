(** One fixed set of literal model and finite-base conditions for insertion
    scope. The seed is the original source carrier, never an expanded output. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticBinaryConstructors
  ArithmeticContextInsertionSyntax ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions.
From PTSrk.SelfConsistency Require Import ArithmeticLocalAssignments ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticInsertionBaseSyntax.
Module ArithmeticInsertionScopeSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Import ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Record parameters:=InsertionScopeParameters {
  src_bound:term;
  src_table:term;
  shift_bound:term;
  shift_table:term;
  context_bound:term;
  context_table:term;
  insert_bound:term;
  insert_table:term;
  aux_bound:term;
  aux_table:term;
  base_table:term
}.
Definition map_parameters (f:term->term) P:=InsertionScopeParameters (f (src_bound P)) (f (src_table P)) (f (shift_bound P)) (f (shift_table P)) (f (context_bound P)) (f (context_table P)) (f (insert_bound P)) (f (insert_table P)) (f (aux_bound P)) (f (aux_table P)) (f (base_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [src_bound src_table shift_bound shift_table context_bound context_table insert_bound insert_table aux_bound aux_table base_table];repeat rewrite H;reflexivity. Qed.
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

Definition conditions P:=
  And (model (src_bound P) (src_table P) (Succ (src_bound P))) (And (model (shift_bound P) (shift_table P) (Succ (shift_bound P))) (And (model (context_bound P) (context_table P) (Succ (context_bound P))) (And (ArithmeticContextInsertionSyntax.model (insert_bound P) (shift_table P) (Succ (shift_bound P)) (base_table P) (Succ (aux_bound P)) (insert_table P) (Succ (insert_bound P))) (And (ArithmeticInsertionBaseSyntax.table (src_bound P) (context_bound P) (context_table P) (aux_bound P) (aux_table P) (base_table P)) (And (Le (ArithmeticShiftEnvelopes.limit (src_bound P)) (shift_bound P)) (And (Le (shift_bound P) (context_bound P)) (And (Le (ArithmeticContextInsertionBounds.limit (src_bound P)) (context_bound P)) (And (Le (ArithmeticContextInsertionBounds.limit (src_bound P)) (insert_bound P)) (Eq Zero Zero))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof.
  destruct P;unfold conditions,rename_parameters,map_parameters;cbn [src_bound src_table shift_bound shift_table context_bound context_table insert_bound insert_table aux_bound aux_table base_table rename_formula].
  rewrite !model_rename,ArithmeticContextInsertionSyntax.model_rename,ArithmeticInsertionBaseSyntax.table_rename,
    ArithmeticShiftEnvelopes.limit_rename,!ArithmeticContextInsertionBounds.limit_rename;reflexivity.
Qed.
Definition source_original G P (H:derives G (conditions P)) : derives G (model (src_bound P) (src_table P) (Succ (src_bound P))).
Proof. exact (and_left _ _ _ H). Defined.
Definition shift_original G P (H:derives G (conditions P)) : derives G (model (shift_bound P) (shift_table P) (Succ (shift_bound P))).
Proof. eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition context_original G P (H:derives G (conditions P)) : derives G (model (context_bound P) (context_table P) (Succ (context_bound P))).
Proof. eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition insertion_model G P (H:derives G (conditions P)) : derives G (ArithmeticContextInsertionSyntax.model (insert_bound P) (shift_table P) (Succ (shift_bound P)) (base_table P) (Succ (aux_bound P)) (insert_table P) (Succ (insert_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition base_certificate G P (H:derives G (conditions P)) : derives G (ArithmeticInsertionBaseSyntax.table (src_bound P) (context_bound P) (context_table P) (aux_bound P) (aux_table P) (base_table P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition shift_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticShiftEnvelopes.limit (src_bound P)) (shift_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition shift_context_capacity G P (H:derives G (conditions P)) : derives G (Le (shift_bound P) (context_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition context_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticContextInsertionBounds.limit (src_bound P)) (context_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition insertion_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticContextInsertionBounds.limit (src_bound P)) (insert_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
End ArithmeticInsertionScopeSetup.
Print Assumptions ArithmeticInsertionScopeSetup.insertion_model.
Print Assumptions ArithmeticInsertionScopeSetup.base_certificate.
