(** Fixed finite models for structural standard readback. This record contains arithmetic
    terms only; no normalization, totality or soundness assertion is a field. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments.
Module ArithmeticStandardTraceParameters.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Record parameters:=StandardTraceParameters {
 seed:term;
 syntax_bound:term;
 syntax_table:term;
 source_normal_bound:term;
 source_normal_table:term;
 path_bound:term;
 path_table:term;
 standard_bound:term;
 standard_table:term;
 target_syntax_bound:term;
 target_syntax_table:term;
 normal_bound:term;
 normal_table:term;
 lifted_path_table:term;
 trace_bound:term;
 trace_table:term;
 cost_bound:term;
 cost_table:term
}.
Definition map_parameters (f:term->term) P:=StandardTraceParameters (f (seed P)) (f (syntax_bound P)) (f (syntax_table P)) (f (source_normal_bound P)) (f (source_normal_table P)) (f (path_bound P)) (f (path_table P)) (f (standard_bound P)) (f (standard_table P)) (f (target_syntax_bound P)) (f (target_syntax_table P)) (f (normal_bound P)) (f (normal_table P)) (f (lifted_path_table P)) (f (trace_bound P)) (f (trace_table P)) (f (cost_bound P)) (f (cost_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table];repeat rewrite H;reflexivity. Qed.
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

End ArithmeticStandardTraceParameters.
Print Assumptions ArithmeticStandardTraceParameters.parameters_inst.
Print Assumptions ArithmeticStandardTraceParameters.parameters_assign.
