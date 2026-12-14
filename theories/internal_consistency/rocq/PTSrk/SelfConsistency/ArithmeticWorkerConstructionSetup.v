(** Fixed independent source, root/lift and transport models for the joint
    constructive induction. Conditions contain only finite models and explicit
    numerical covers; no destination worker success is a condition. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticVariableEnvironmentProgram ArithmeticVariableListBounds ArithmeticSingleEnvironmentBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNaturalitySetup ArithmeticIteratedEnvironmentSetup ArithmeticWorkerSourceScope ArithmeticWorkerTransportOutput ArithmeticWorkerTransportSyntax ArithmeticWorkerTransportResults.
Module ArithmeticWorkerConstructionSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Record parameters:=WorkerConstructionParameters {
 source:ArithmeticHereditaryNormalSetup.parameters;
 transport:ArithmeticHereditaryNaturalitySetup.parameters;
 lifts:ArithmeticIteratedEnvironmentSetup.parameters;
 scope_bound:term;
 scope_table:term;
 destination_bound:term;
 destination_table:term;
 root_worker:term;
 root_identity:term
}.
Definition map_parameters (f:term->term) P:=WorkerConstructionParameters (ArithmeticHereditaryNormalSetup.map_parameters f (source P)) (ArithmeticHereditaryNaturalitySetup.map_parameters f (transport P)) (ArithmeticIteratedEnvironmentSetup.map_parameters f (lifts P)) (f (scope_bound P)) (f (scope_table P)) (f (destination_bound P)) (f (destination_table P)) (f (root_worker P)) (f (root_identity P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. unfold map_parameters;f_equal;first [apply ArithmeticHereditaryNormalSetup.map_parameters_ext;exact H|apply ArithmeticHereditaryNaturalitySetup.map_parameters_ext;exact H|apply ArithmeticIteratedEnvironmentSetup.map_parameters_ext;exact H|apply H]. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;unfold map_parameters;cbn [source transport lifts scope_bound scope_table destination_bound destination_table root_worker root_identity];rewrite ArithmeticHereditaryNormalSetup.map_parameters_identity,ArithmeticHereditaryNaturalitySetup.map_parameters_identity,ArithmeticIteratedEnvironmentSetup.map_parameters_identity;reflexivity. Qed.
Definition rename_parameters f:=map_parameters (rename_term f).
Definition subst_parameters f:=map_parameters (subst_term f).
Definition up_parameters n:=rename_parameters (fun i=>n+i).
Lemma up_parameters_rename n P f : rename_parameters (lift_many n f) (up_parameters n P)=up_parameters n (rename_parameters f P).
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply up_rename. Qed.
Lemma up_parameters_subst n P f : subst_parameters (ArithmeticGroundHornSyntax.lifts n f) (up_parameters n P)=up_parameters n (subst_parameters f P).
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lifted_up. Qed.
Lemma parameters_inst P t : subst_parameters (replace_zero t) (rename_parameters Datatypes.S P)=P.
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply instantiate_shift_term|apply map_parameters_identity]. Qed.
Lemma parameters_assign n P a : subst_parameters (assign n a) (up_parameters n P)=P.
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply assign_up|apply map_parameters_identity]. Qed.
Lemma parameters_shift P f : rename_parameters (lift_rename f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (rename_parameters f P).
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply rename_shift. Qed.
Lemma parameters_lift P f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. unfold subst_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lift_shift. Qed.
Definition conditions P:=And (ArithmeticHereditaryNormalSetup.conditions (source P)) (
 And (ArithmeticHereditaryNaturalitySetup.conditions (transport P)) (
 And (ArithmeticIteratedEnvironmentSetup.conditions (lifts P)) (
 And (model (scope_bound P) (scope_table P) (Succ (scope_bound P))) (
 And (ArithmeticHereditaryFacts.model (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P)) (ArithmeticIteratedEnvironmentSetup.base_table (lifts P)) (Succ (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))) (root_worker P) (Succ (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P)))) (
 And (ArithmeticVariableEnvironmentProgram.model (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P)) (ArithmeticIteratedEnvironmentSetup.base_table (lifts P)) (Succ (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))) (root_identity P) (Succ (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P)))) (
 And (ArithmeticWorkerTransportSyntax.target_model (transport P) (destination_bound P) (destination_table P)) (
 And (Le (ArithmeticHereditaryNormalSetup.syntax_bound (source P)) (scope_bound P)) (
 And (Le (ArithmeticWorkerSourceScope.head_limit (source P)) (scope_bound P)) (
 And (Le (ArithmeticHereditaryNormalSetup.syntax_bound (source P)) (ArithmeticHereditaryNaturalitySetup.syntax_bound (transport P))) (
 And (Le (Succ (Succ (ArithmeticHereditaryNormalSetup.worker_bound (source P)))) (ArithmeticHereditaryNaturalitySetup.worker_bound (transport P))) (
 And (Le (Succ (Succ (ArithmeticHereditaryNormalSetup.worker_bound (source P)))) (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))) (
 And (Le (ArithmeticIteratedEnvironmentSetup.completion_bound (lifts P)) (ArithmeticHereditaryNaturalitySetup.syntax_bound (transport P))) (
 And (Le (ArithmeticIteratedEnvironmentSetup.target_bound (lifts P)) (ArithmeticHereditaryNaturalitySetup.worker_bound (transport P))) (
 And (Le (ArithmeticIteratedEnvironmentSetup.append_bound (lifts P)) (ArithmeticHereditaryNaturalitySetup.worker_bound (transport P))) (
 And (Le (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P)) (ArithmeticHereditaryNaturalitySetup.syntax_bound (transport P))) (
 And (Le (ArithmeticIteratedEnvironmentSetup.source_bound (lifts P)) (ArithmeticHereditaryNaturalitySetup.worker_bound (transport P))) (
 And (Le (ArithmeticWorkerTransportOutput.shift_limit (scope_bound P)) (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))) (
 And (Le (ArithmeticVariableListBounds.limit (scope_bound P)) (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))) (
 And (Le (ArithmeticSingleEnvironmentBounds.limit (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))) (ArithmeticIteratedEnvironmentSetup.source_bound (lifts P))) (
 And (Le (ArithmeticWorkerTransportOutput.output_limit (scope_bound P)) (ArithmeticHereditaryNaturalitySetup.worker_bound (transport P))) (
 And (Le (ArithmeticWorkerTransportOutput.composite_query (transport P)) (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P))) (
 And (Le (ArithmeticWorkerTransportSyntax.replacement_limit (transport P)) (destination_bound P)) (
 And (Le (ArithmeticWorkerTransportResults.application_limit (transport P)) (destination_bound P)) (
 And (Le (ArithmeticWorkerTransportResults.substitution_limit (transport P)) (destination_bound P)) (
 And (Le (ArithmeticHereditaryNaturalitySetup.lookup_bound (transport P)) (destination_bound P)) (
 And (Le (ArithmeticHereditaryNaturalitySetup.worker_bound (transport P)) (destination_bound P)) (
 And (Le (invoke Scope [(ArithmeticHereditaryNaturalitySetup.worker_bound (transport P));(ArithmeticHereditaryNaturalitySetup.worker_bound (transport P))]) (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P))) (Eq Zero Zero)))))))))))))))))))))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite ArithmeticHereditaryNormalSetup.conditions_rename,ArithmeticHereditaryNaturalitySetup.conditions_rename,ArithmeticIteratedEnvironmentSetup.conditions_rename,model_rename,ArithmeticHereditaryFacts.model_rename,ArithmeticVariableEnvironmentProgram.model_rename,ArithmeticWorkerTransportSyntax.target_model_rename,ArithmeticWorkerSourceScope.head_limit_rename,ArithmeticWorkerTransportOutput.shift_limit_rename,ArithmeticVariableListBounds.limit_rename,ArithmeticSingleEnvironmentBounds.limit_rename,ArithmeticWorkerTransportOutput.output_limit_rename,ArithmeticWorkerTransportOutput.composite_query_rename,ArithmeticWorkerTransportSyntax.replacement_limit_rename,ArithmeticWorkerTransportResults.application_limit_rename,ArithmeticWorkerTransportResults.substitution_limit_rename,invoke_rename;reflexivity. Qed.
Definition source_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryNormalSetup.conditions (source P)).
Proof. eapply and_left;exact H. Defined.
Definition transport_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryNaturalitySetup.conditions (transport P)).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition lift_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticIteratedEnvironmentSetup.conditions (lifts P)).
Proof. eapply and_left;eapply and_right;eapply and_right;exact H. Defined.
Definition scope_model G P (H:derives G (conditions P)) : derives G (model (scope_bound P) (scope_table P) (Succ (scope_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition root_model G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P)) (ArithmeticIteratedEnvironmentSetup.base_table (lifts P)) (Succ (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))) (root_worker P) (Succ (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P)))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition root_identity_model G P (H:derives G (conditions P)) : derives G (ArithmeticVariableEnvironmentProgram.model (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P)) (ArithmeticIteratedEnvironmentSetup.base_table (lifts P)) (Succ (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))) (root_identity P) (Succ (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P)))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition destination_model G P (H:derives G (conditions P)) : derives G (ArithmeticWorkerTransportSyntax.target_model (transport P) (destination_bound P) (destination_table P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition source_scope_include G P (H:derives G (conditions P)) : derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound (source P)) (scope_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition source_scope_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticWorkerSourceScope.head_limit (source P)) (scope_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition source_syntax_include G P (H:derives G (conditions P)) : derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound (source P)) (ArithmeticHereditaryNaturalitySetup.syntax_bound (transport P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition source_ambient_cover G P (H:derives G (conditions P)) : derives G (Le (Succ (Succ (ArithmeticHereditaryNormalSetup.worker_bound (source P)))) (ArithmeticHereditaryNaturalitySetup.worker_bound (transport P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition lift_depth_cover G P (H:derives G (conditions P)) : derives G (Le (Succ (Succ (ArithmeticHereditaryNormalSetup.worker_bound (source P)))) (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition lift_syntax_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticIteratedEnvironmentSetup.completion_bound (lifts P)) (ArithmeticHereditaryNaturalitySetup.syntax_bound (transport P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition lift_worker_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticIteratedEnvironmentSetup.target_bound (lifts P)) (ArithmeticHereditaryNaturalitySetup.worker_bound (transport P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition lift_output_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticIteratedEnvironmentSetup.append_bound (lifts P)) (ArithmeticHereditaryNaturalitySetup.worker_bound (transport P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition root_syntax_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P)) (ArithmeticHereditaryNaturalitySetup.syntax_bound (transport P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition root_worker_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticIteratedEnvironmentSetup.source_bound (lifts P)) (ArithmeticHereditaryNaturalitySetup.worker_bound (transport P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition root_shift_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticWorkerTransportOutput.shift_limit (scope_bound P)) (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition root_identity_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticVariableListBounds.limit (scope_bound P)) (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition root_construction_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticSingleEnvironmentBounds.limit (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))) (ArithmeticIteratedEnvironmentSetup.source_bound (lifts P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition output_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticWorkerTransportOutput.output_limit (scope_bound P)) (ArithmeticHereditaryNaturalitySetup.worker_bound (transport P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition composite_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticWorkerTransportOutput.composite_query (transport P)) (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition replacement_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticWorkerTransportSyntax.replacement_limit (transport P)) (destination_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition application_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticWorkerTransportResults.application_limit (transport P)) (destination_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition substitution_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticWorkerTransportResults.substitution_limit (transport P)) (destination_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition lookup_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticHereditaryNaturalitySetup.lookup_bound (transport P)) (destination_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition destination_cover G P (H:derives G (conditions P)) : derives G (Le (ArithmeticHereditaryNaturalitySetup.worker_bound (transport P)) (destination_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition sort_scope_cover G P (H:derives G (conditions P)) : derives G (Le (invoke Scope [(ArithmeticHereditaryNaturalitySetup.worker_bound (transport P));(ArithmeticHereditaryNaturalitySetup.worker_bound (transport P))]) (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
End ArithmeticWorkerConstructionSetup.
Print Assumptions ArithmeticWorkerConstructionSetup.conditions_rename.
