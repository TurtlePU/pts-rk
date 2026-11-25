(** Fixed source, offset, context and destination models for joint typing transport. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticStandardOffsetSetup ArithmeticOffsetNormalBridge ArithmeticOffsetSubstitutionSetup ArithmeticOffsetContextParameters.
Module ArithmeticTypingOffsetParameters.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks.
Record parameters:=TypingOffsetParameters {
 standards:ArithmeticStandardOffsetSetup.parameters;
 src_bound:term;
 src_original:term;
 src_aux:term;
 scope_bound:term;
 scope_table:term;
 context_bound:term;
 insert_table:term;
 out_bound:term;
 out_original:term;
 out_aux_bound:term;
 out_aux:term;
 amount:term
}.
Definition map_parameters (f:term->term) P:=TypingOffsetParameters
 (ArithmeticStandardOffsetSetup.map_parameters f (standards P)) (f (src_bound P)) (f (src_original P)) (f (src_aux P)) (f (scope_bound P)) (f (scope_table P)) (f (context_bound P)) (f (insert_table P)) (f (out_bound P)) (f (out_original P)) (f (out_aux_bound P)) (f (out_aux P)) (f (amount P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [standards src_bound src_original src_aux scope_bound scope_table context_bound insert_table out_bound out_original out_aux_bound out_aux amount];
 rewrite (ArithmeticStandardOffsetSetup.map_parameters_ext _ f g H);repeat rewrite H;reflexivity. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;unfold map_parameters;cbn [standards src_bound src_original src_aux scope_bound scope_table context_bound insert_table out_bound out_original out_aux_bound out_aux amount];rewrite ArithmeticStandardOffsetSetup.map_parameters_compose;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;unfold map_parameters;cbn [standards src_bound src_original src_aux scope_bound scope_table context_bound insert_table out_bound out_original out_aux_bound out_aux amount];rewrite ArithmeticStandardOffsetSetup.map_parameters_identity;reflexivity. Qed.
Definition rename_parameters f:=map_parameters (rename_term f).
Definition subst_parameters f:=map_parameters (subst_term f).
Definition up_parameters n:=rename_parameters (fun i=>n+i).
Lemma up_parameters_rename n P f : rename_parameters (lift_many n f) (up_parameters n P)=up_parameters n (rename_parameters f P).
Proof. unfold up_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply up_rename. Qed.
Lemma up_parameters_subst n P f : subst_parameters (lifts n f) (up_parameters n P)=up_parameters n (subst_parameters f P).
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lifted_up. Qed.
Lemma parameters_inst P t : subst_parameters (replace_zero t) (rename_parameters S P)=P.
Proof. unfold rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply instantiate_shift_term|apply map_parameters_identity]. Qed.
Lemma parameters_assign n P a : subst_parameters (assign n a) (up_parameters n P)=P.
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply assign_up|apply map_parameters_identity]. Qed.
Lemma parameters_shift P f : rename_parameters (lift_rename f) (rename_parameters S P)=rename_parameters S (rename_parameters f P).
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply rename_shift. Qed.
Definition substitutions P:=ArithmeticOffsetNormalBridge.substitutions (standards P).
Definition offset_bound P:=ArithmeticOffsetSubstitutionSetup.offset_bound (substitutions P).
Definition offset_table P:=ArithmeticOffsetSubstitutionSetup.offset_table (substitutions P).
Definition contexts P:=ArithmeticOffsetContextParameters.OffsetContextParameters (substitutions P)
 (scope_bound P) (scope_table P) (out_bound P) (out_original P) (out_aux_bound P) (out_aux P) (amount P) (context_bound P).
Lemma contexts_rename P f : ArithmeticOffsetContextParameters.rename_parameters f (contexts P)=contexts (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma contexts_subst P f : ArithmeticOffsetContextParameters.subst_parameters f (contexts P)=contexts (subst_parameters f P).
Proof. reflexivity. Qed.
Lemma substitutions_rename P f : ArithmeticOffsetSubstitutionSetup.rename_parameters f (substitutions P)=substitutions (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma substitutions_subst P f : ArithmeticOffsetSubstitutionSetup.subst_parameters f (substitutions P)=substitutions (subst_parameters f P).
Proof. reflexivity. Qed.
End ArithmeticTypingOffsetParameters.
