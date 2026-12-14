(** Acyclic model interface for typed single substitution. The additional
    clauses are actual models and numerical capacities, never success or totality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticLocalAssignments ArithmeticDigitSubstitution
 ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup
 ArithmeticIdentityReplaceSetup ArithmeticWorkerConstructionSetup ArithmeticTypingShiftSetup
 ArithmeticTypedLiftSetup ArithmeticContextLookupModelSyntax ArithmeticScopeCarrier
 ArithmeticNormalCallBounds ArithmeticSingleEnvironmentBounds.
Module ArithmeticTypedSingleSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Record parameters:=TypedSingleParameters {
 lift_setup:ArithmeticTypedLiftSetup.parameters;
 identity:ArithmeticIdentityReplaceSetup.parameters;
 lookup_table:term; lookup_aux:term
}.
Definition source H:=ArithmeticTypedLiftSetup.old_source (lift_setup H).
Definition source_transport H:=ArithmeticTypedLiftSetup.source_transport (lift_setup H).
Definition new_source H:=ArithmeticTypedLiftSetup.new_source (lift_setup H).
Definition worker H:=ArithmeticTypedLiftSetup.worker (lift_setup H).
Definition worker_source H:=ArithmeticTypedLiftSetup.old_target (lift_setup H).
Definition target_transport H:=ArithmeticTypedLiftSetup.target_transport (lift_setup H).
Definition target H:=ArithmeticTypedLiftSetup.new_target (lift_setup H).
Definition lookup_bound H:=ArithmeticContextLookupModelSyntax.completion_limit
 (ArithmeticTypingShiftSetup.context_bound (source_transport H)).
Definition map_parameters (f:term->term) H:=TypedSingleParameters
 (ArithmeticTypedLiftSetup.map_parameters f (lift_setup H))
 (ArithmeticIdentityReplaceSetup.map_parameters f (identity H)) (f (lookup_table H)) (f (lookup_aux H)).
Lemma map_parameters_ext H f g (E:forall t,f t=g t) : map_parameters f H=map_parameters g H.
Proof. unfold map_parameters;f_equal;
 first [apply ArithmeticTypedLiftSetup.map_parameters_ext;exact E|
 apply ArithmeticIdentityReplaceSetup.map_parameters_ext;exact E|apply E]. Qed.
Lemma map_parameters_compose H f g : map_parameters f (map_parameters g H)=map_parameters (fun t=>f (g t)) H.
Proof. destruct H;unfold map_parameters;cbn [lift_setup identity lookup_table lookup_aux];
 rewrite ArithmeticTypedLiftSetup.map_parameters_compose,ArithmeticIdentityReplaceSetup.map_parameters_compose;reflexivity. Qed.
Lemma map_parameters_identity H : map_parameters (fun t=>t) H=H.
Proof. destruct H;unfold map_parameters;cbn [lift_setup identity lookup_table lookup_aux];
 rewrite ArithmeticTypedLiftSetup.map_parameters_identity,ArithmeticIdentityReplaceSetup.map_parameters_identity;reflexivity. Qed.
Definition rename_parameters f:=map_parameters (rename_term f).
Definition subst_parameters f:=map_parameters (subst_term f).
Definition up_parameters n:=rename_parameters (fun i=>n+i).
Lemma parameters_inst H t : subst_parameters (replace_zero t) (rename_parameters Datatypes.S H)=H.
Proof. unfold subst_parameters,rename_parameters;rewrite map_parameters_compose;
 transitivity (map_parameters (fun t=>t) H);[apply map_parameters_ext;intro u;apply instantiate_shift_term|apply map_parameters_identity]. Qed.
Lemma parameters_assign n H a : subst_parameters (assign n a) (up_parameters n H)=H.
Proof. unfold subst_parameters,up_parameters,rename_parameters;rewrite map_parameters_compose;
 transitivity (map_parameters (fun t=>t) H);[apply map_parameters_ext;intro u;apply assign_up|apply map_parameters_identity]. Qed.
Lemma lookup_bound_rename H f : rename_term f (lookup_bound H)=lookup_bound (rename_parameters f H).
Proof. unfold lookup_bound;rewrite ArithmeticContextLookupModelSyntax.completion_limit_rename;reflexivity. Qed.
Definition conditions H:=And (ArithmeticTypedLiftSetup.conditions (lift_setup H)) (And (ArithmeticIdentityReplaceSetup.conditions (identity H)) (And (model (lookup_bound H) (lookup_table H) (Succ (lookup_bound H))) (And (ArithmeticNormalizedFacts.model (ArithmeticHereditaryNormalSetup.normal_bound (source H)) (lookup_table H) (Succ (lookup_bound H)) (lookup_aux H) (Succ (ArithmeticHereditaryNormalSetup.normal_bound (source H)))) (And (Le (lookup_bound H) (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))) (And (Le (ArithmeticScopeCarrier.scope_limit (Add (ArithmeticHereditaryNormalSetup.normal_bound (source H)) (lookup_bound H))) (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))) (And (Le (ArithmeticNormalCallBounds.both_head (Add (ArithmeticHereditaryNormalSetup.normal_bound (source H)) (lookup_bound H)) (Add (ArithmeticHereditaryNormalSetup.normal_bound (source H)) (lookup_bound H))) (ArithmeticIdentityReplaceSetup.normal_bound (identity H))) (And (Le (ArithmeticHereditaryNormalSetup.normal_bound (source H)) (ArithmeticIdentityReplaceSetup.normal_bound (identity H))) (And (Le (ArithmeticIdentityReplaceSetup.syntax_bound (identity H)) (ArithmeticHereditaryNormalSetup.syntax_bound (worker_source H))) (And (Le (ArithmeticIdentityReplaceSetup.worker_bound (identity H)) (ArithmeticHereditaryNormalSetup.worker_bound (worker_source H))) (And (Le (ArithmeticSingleEnvironmentBounds.limit (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))) (ArithmeticHereditaryNormalSetup.worker_bound (worker_source H))) (And (Le (ArithmeticIdentityReplaceSetup.normal_bound (identity H)) (ArithmeticHereditaryNormalSetup.normal_bound (worker_source H))) (And (Le (ArithmeticHereditaryNormalSetup.worker_bound (worker_source H)) (ArithmeticTypingShiftSetup.src_bound (target_transport H))) (Eq Zero Zero))))))))))))).
Lemma conditions_rename H f : rename_formula f (conditions H)=conditions (rename_parameters f H).
Proof. unfold conditions;cbn [rename_formula];
 rewrite ArithmeticTypedLiftSetup.conditions_rename,ArithmeticIdentityReplaceSetup.conditions_rename,
 model_rename,ArithmeticNormalizedFacts.model_rename,ArithmeticScopeCarrier.scope_limit_rename,
 ArithmeticNormalCallBounds.both_rename,ArithmeticSingleEnvironmentBounds.limit_rename;
 cbn [rename_term];rewrite !lookup_bound_rename;reflexivity. Qed.
Definition models G H (HM:derives G (conditions H)) : derives G (ArithmeticTypedLiftSetup.conditions (lift_setup H)).
Proof. eapply and_left;exact HM. Defined.
Definition identity_model G H (HM:derives G (conditions H)) : derives G (ArithmeticIdentityReplaceSetup.conditions (identity H)).
Proof. eapply and_left;eapply and_right;exact HM. Defined.
Definition lookup_model G H (HM:derives G (conditions H)) : derives G (model (lookup_bound H) (lookup_table H) (Succ (lookup_bound H))).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HM. Defined.
Definition lookup_normal_model G H (HM:derives G (conditions H)) : derives G (ArithmeticNormalizedFacts.model (ArithmeticHereditaryNormalSetup.normal_bound (source H)) (lookup_table H) (Succ (lookup_bound H)) (lookup_aux H) (Succ (ArithmeticHereditaryNormalSetup.normal_bound (source H)))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition lookup_identity_cover G H (HM:derives G (conditions H)) : derives G (Le (lookup_bound H) (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition lookup_scope_cover G H (HM:derives G (conditions H)) : derives G (Le (ArithmeticScopeCarrier.scope_limit (Add (ArithmeticHereditaryNormalSetup.normal_bound (source H)) (lookup_bound H))) (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition lookup_normal_cover G H (HM:derives G (conditions H)) : derives G (Le (ArithmeticNormalCallBounds.both_head (Add (ArithmeticHereditaryNormalSetup.normal_bound (source H)) (lookup_bound H)) (Add (ArithmeticHereditaryNormalSetup.normal_bound (source H)) (lookup_bound H))) (ArithmeticIdentityReplaceSetup.normal_bound (identity H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition source_normal_cover G H (HM:derives G (conditions H)) : derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound (source H)) (ArithmeticIdentityReplaceSetup.normal_bound (identity H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition identity_syntax_cover G H (HM:derives G (conditions H)) : derives G (Le (ArithmeticIdentityReplaceSetup.syntax_bound (identity H)) (ArithmeticHereditaryNormalSetup.syntax_bound (worker_source H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition identity_worker_cover G H (HM:derives G (conditions H)) : derives G (Le (ArithmeticIdentityReplaceSetup.worker_bound (identity H)) (ArithmeticHereditaryNormalSetup.worker_bound (worker_source H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition single_cover G H (HM:derives G (conditions H)) : derives G (Le (ArithmeticSingleEnvironmentBounds.limit (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))) (ArithmeticHereditaryNormalSetup.worker_bound (worker_source H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition identity_normal_cover G H (HM:derives G (conditions H)) : derives G (Le (ArithmeticIdentityReplaceSetup.normal_bound (identity H)) (ArithmeticHereditaryNormalSetup.normal_bound (worker_source H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition variable_cover G H (HM:derives G (conditions H)) : derives G (Le (ArithmeticHereditaryNormalSetup.worker_bound (worker_source H)) (ArithmeticTypingShiftSetup.src_bound (target_transport H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
End ArithmeticTypedSingleSetup.
Print Assumptions ArithmeticTypedSingleSetup.conditions_rename.
Print Assumptions ArithmeticTypedSingleSetup.variable_cover.
