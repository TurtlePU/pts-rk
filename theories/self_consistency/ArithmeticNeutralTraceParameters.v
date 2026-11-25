(** Fixed data for neutral application. This record contains arithmetic
    terms only; no normalization, totality or soundness assertion is a field. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments.
Module ArithmeticNeutralTraceParameters.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Record parameters:=NeutralTraceParameters {
 seed:term;
 intermediate:term;
 certificate_index:term;
 source_bound:term;
 source_table:term;
 normal_bound:term;
 syntax_table:term;
 syntax_size:term;
 normal_table:term;
 target_bound:term;
 target_table:term;
 cost_bound:term;
 cost_table:term;
 context_length:term;
 argument:term;
 argument_certificate:term;
 argument_target:term;
 function_target:term;
 argument_count:term
}.
Definition map_parameters (f:term->term) P:=NeutralTraceParameters (f (seed P)) (f (intermediate P)) (f (certificate_index P)) (f (source_bound P)) (f (source_table P)) (f (normal_bound P)) (f (syntax_table P)) (f (syntax_size P)) (f (normal_table P)) (f (target_bound P)) (f (target_table P)) (f (cost_bound P)) (f (cost_table P)) (f (context_length P)) (f (argument P)) (f (argument_certificate P)) (f (argument_target P)) (f (function_target P)) (f (argument_count P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count];repeat rewrite H;reflexivity. Qed.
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

End ArithmeticNeutralTraceParameters.
Print Assumptions ArithmeticNeutralTraceParameters.parameters_inst.
Print Assumptions ArithmeticNeutralTraceParameters.parameters_assign.
