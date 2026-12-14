(** Fixed external models and offset amount for direct-offset contexts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticOffsetSubstitutionSetup.
Module ArithmeticOffsetContextParameters.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks.
Record parameters:=OffsetContextParameters {
 substitutions:ArithmeticOffsetSubstitutionSetup.parameters;
 src_bound:term;
 src_original:term;
 out_bound:term;
 out_original:term;
 out_aux_bound:term;
 out_aux:term;
 amount:term;
 context_bound:term
}.
Definition map_parameters (f:term->term) P:=OffsetContextParameters
 (ArithmeticOffsetSubstitutionSetup.map_parameters f (substitutions P)) (f (src_bound P)) (f (src_original P)) (f (out_bound P)) (f (out_original P)) (f (out_aux_bound P)) (f (out_aux P)) (f (amount P)) (f (context_bound P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [substitutions src_bound src_original out_bound out_original out_aux_bound out_aux amount context_bound];
 rewrite (ArithmeticOffsetSubstitutionSetup.map_parameters_ext _ f g H);repeat rewrite H;reflexivity. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;unfold map_parameters;cbn [substitutions src_bound src_original out_bound out_original out_aux_bound out_aux amount context_bound];
 rewrite ArithmeticOffsetSubstitutionSetup.map_parameters_compose;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;unfold map_parameters;cbn [substitutions src_bound src_original out_bound out_original out_aux_bound out_aux amount context_bound];
 rewrite ArithmeticOffsetSubstitutionSetup.map_parameters_identity;reflexivity. Qed.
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
Lemma substitutions_rename P f : substitutions (rename_parameters f P)=ArithmeticOffsetSubstitutionSetup.rename_parameters f (substitutions P).
Proof. reflexivity. Qed.
Lemma substitutions_subst P f : substitutions (subst_parameters f P)=ArithmeticOffsetSubstitutionSetup.subst_parameters f (substitutions P).
Proof. reflexivity. Qed.
End ArithmeticOffsetContextParameters.
