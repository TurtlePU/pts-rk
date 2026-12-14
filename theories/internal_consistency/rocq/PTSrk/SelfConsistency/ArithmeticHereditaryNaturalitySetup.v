(** Fixed finite models for the joint hereditary renaming induction.
    Covers are explicit numeric inequalities; no worker-success law is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticEnvironmentMapSetup ArithmeticEnvironmentAlignmentSetup ArithmeticIdentityAlignmentSyntax ArithmeticMappedLookupConstruction.
Module ArithmeticHereditaryNaturalitySetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Record parameters:=HereditaryNaturalityParameters {
  syntax_bound:term;
  worker_bound:term;
  completion_bound:term;
  map_bound:term;
  syntax_table:term;
  worker_table:term;
  completion_table:term;
  map_table:term;
  lookup_bound:term;
  lookup_table:term
}.
Definition map_parameters (f:term->term) P:=HereditaryNaturalityParameters (f (syntax_bound P)) (f (worker_bound P)) (f (completion_bound P)) (f (map_bound P)) (f (syntax_table P)) (f (worker_table P)) (f (completion_table P)) (f (map_table P)) (f (lookup_bound P)) (f (lookup_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [syntax_bound worker_bound completion_bound map_bound syntax_table worker_table completion_table map_table lookup_bound lookup_table];repeat rewrite H;reflexivity. Qed.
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

Definition base P:=ArithmeticEnvironmentMapSetup.EnvironmentMapParameters
 (syntax_bound P) (worker_bound P) (completion_bound P) (map_bound P)
 (syntax_table P) (worker_table P) (completion_table P) (map_table P).
Lemma base_rename P f : base (rename_parameters f P)=ArithmeticEnvironmentMapSetup.rename_parameters f (base P).
Proof. reflexivity. Qed.
Lemma base_subst P f : base (subst_parameters f P)=ArithmeticEnvironmentMapSetup.subst_parameters f (base P).
Proof. reflexivity. Qed.
Definition conditions P:=And (ArithmeticEnvironmentAlignmentSetup.conditions (base P))
 (And (ArithmeticIdentityAlignmentSyntax.zero_guard (base P))
 (And (ArithmeticMappedLookupConstruction.output_model (base P) (lookup_bound P) (lookup_table P))
 (Le (ArithmeticMappedLookupConstruction.limit (base P)) (lookup_bound P)))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite ArithmeticEnvironmentAlignmentSetup.conditions_rename,ArithmeticIdentityAlignmentSyntax.zero_guard_rename,ArithmeticMappedLookupConstruction.output_model_rename,ArithmeticMappedLookupConstruction.limit_rename;reflexivity. Qed.
Definition alignment_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticEnvironmentAlignmentSetup.conditions (base P)).
Proof. eapply and_left;exact H. Defined.
Definition map_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticEnvironmentMapSetup.conditions (base P)).
Proof. apply ArithmeticEnvironmentAlignmentSetup.core;exact (alignment_conditions G P H). Defined.
Definition original_model G P (H:derives G (conditions P)) : derives G (model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))).
Proof. exact (ArithmeticEnvironmentMapSetup.original_model G (base P) (map_conditions G P H)). Defined.
Definition worker_model G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))).
Proof. exact (ArithmeticEnvironmentMapSetup.worker_model G (base P) (map_conditions G P H)). Defined.
Definition completion_model G P (H:derives G (conditions P)) : derives G (model (completion_bound P) (completion_table P) (Succ (completion_bound P))).
Proof. exact (ArithmeticEnvironmentMapSetup.completion_model G (base P) (map_conditions G P H)). Defined.
Definition zero_guard G P (H:derives G (conditions P)) : derives G (ArithmeticIdentityAlignmentSyntax.zero_guard (base P)).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition lookup_model G P (H:derives G (conditions P)) : derives G (ArithmeticMappedLookupConstruction.output_model (base P) (lookup_bound P) (lookup_table P)).
Proof. eapply and_left;eapply and_right;eapply and_right;exact H. Defined.
Definition lookup_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticMappedLookupConstruction.limit (base P)) (lookup_bound P)).
Proof. eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition mapped P k E F:=ArithmeticEnvironmentMapSetup.mapped (base P) k E F.
Definition aligned P j k E F:=ArithmeticEnvironmentAlignmentSetup.aligned (base P) j k E F.
Definition shifted P k t u:=ArithmeticEnvironmentMapSetup.shifted (base P) k t u.
Lemma mapped_rename P k E F rho : rename_formula rho (mapped P k E F)=mapped (rename_parameters rho P) (rename_term rho k) (rename_term rho E) (rename_term rho F).
Proof. unfold mapped;rewrite ArithmeticEnvironmentMapSetup.mapped_rename;reflexivity. Qed.
Lemma mapped_subst P k E F sigma : subst_formula sigma (mapped P k E F)=mapped (subst_parameters sigma P) (subst_term sigma k) (subst_term sigma E) (subst_term sigma F).
Proof. unfold mapped;rewrite ArithmeticEnvironmentMapSetup.mapped_subst;reflexivity. Qed.
Lemma mapped_bounded P k E F : bounded (mapped P k E F).
Proof. apply fact_bounded. Qed.
Lemma aligned_rename P j k E F rho : rename_formula rho (aligned P j k E F)=aligned (rename_parameters rho P) (rename_term rho j) (rename_term rho k) (rename_term rho E) (rename_term rho F).
Proof. unfold aligned;rewrite ArithmeticEnvironmentAlignmentSetup.aligned_rename;reflexivity. Qed.
Lemma aligned_subst P j k E F sigma : subst_formula sigma (aligned P j k E F)=aligned (subst_parameters sigma P) (subst_term sigma j) (subst_term sigma k) (subst_term sigma E) (subst_term sigma F).
Proof. unfold aligned;rewrite ArithmeticEnvironmentAlignmentSetup.aligned_subst;reflexivity. Qed.
Lemma aligned_bounded P j k E F : bounded (aligned P j k E F).
Proof. apply fact_bounded. Qed.
Lemma shifted_rename P k t u rho : rename_formula rho (shifted P k t u)=shifted (rename_parameters rho P) (rename_term rho k) (rename_term rho t) (rename_term rho u).
Proof. unfold shifted;rewrite ArithmeticEnvironmentMapSetup.shifted_rename;reflexivity. Qed.
Lemma shifted_subst P k t u sigma : subst_formula sigma (shifted P k t u)=shifted (subst_parameters sigma P) (subst_term sigma k) (subst_term sigma t) (subst_term sigma u).
Proof. unfold shifted;rewrite ArithmeticEnvironmentMapSetup.shifted_subst;reflexivity. Qed.
Lemma shifted_bounded P k t u : bounded (shifted P k t u).
Proof. apply fact_bounded. Qed.
End ArithmeticHereditaryNaturalitySetup.
Print Assumptions ArithmeticHereditaryNaturalitySetup.conditions_rename.
