(** Fixed independent source, root/lift and transport models for the joint
    constructive induction. Conditions contain only finite models and explicit
    numerical covers; no destination worker success is a condition. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticVariableEnvironmentProgram ArithmeticVariableListBounds ArithmeticSingleEnvironmentBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNaturalitySetup ArithmeticIteratedEnvironmentSetup ArithmeticWorkerSourceScope ArithmeticPolynomialWorkerOutput ArithmeticWorkerTransportSyntax ArithmeticWorkerTransportResults.
From PTSrk.SelfConsistency Require Import ArithmeticPolynomialWorkerScope ArithmeticWorkerRootBounds ArithmeticWorkerRootReset ArithmeticSourceDepthExport ArithmeticBetaRootResources ArithmeticIdentityLogarithmicBounds ArithmeticEnvironmentShiftRecovery ArithmeticPolynomialEnvironmentScopeRecovery ArithmeticPolynomialShiftSyntax ArithmeticPairSquaring ArithmeticPairEnvelope ArithmeticCallEnvelope.
Module ArithmeticBoundedWorkerSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Record parameters:=BoundedWorkerParameters {
 source:ArithmeticHereditaryNormalSetup.parameters;
 transport:ArithmeticHereditaryNaturalitySetup.parameters;
 lifts:ArithmeticIteratedEnvironmentSetup.parameters;
 scope_bound:term;
 scope_table:term;
 destination_bound:term;
 destination_table:term;
 log_bound:term
}.
Definition map_parameters (f:term->term) P:=BoundedWorkerParameters (ArithmeticHereditaryNormalSetup.map_parameters f (source P)) (ArithmeticHereditaryNaturalitySetup.map_parameters f (transport P)) (ArithmeticIteratedEnvironmentSetup.map_parameters f (lifts P)) (f (scope_bound P)) (f (scope_table P)) (f (destination_bound P)) (f (destination_table P)) (f (log_bound P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. unfold map_parameters;f_equal;first [apply ArithmeticHereditaryNormalSetup.map_parameters_ext;exact H|apply ArithmeticHereditaryNaturalitySetup.map_parameters_ext;exact H|apply ArithmeticIteratedEnvironmentSetup.map_parameters_ext;exact H|apply H]. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;unfold map_parameters;cbn [source transport lifts scope_bound scope_table destination_bound destination_table log_bound];rewrite ArithmeticHereditaryNormalSetup.map_parameters_identity,ArithmeticHereditaryNaturalitySetup.map_parameters_identity,ArithmeticIteratedEnvironmentSetup.map_parameters_identity;reflexivity. Qed.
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
Definition source_size P:=ArithmeticHereditaryNormalSetup.worker_bound (source P).
Definition transport_size P:=ArithmeticHereditaryNaturalitySetup.worker_bound (transport P).
Definition transport_syntax P:=ArithmeticHereditaryNaturalitySetup.syntax_bound (transport P).
Definition argument_bound P:=ArithmeticPairSquaring.square (source_size P).
Definition root_exponent P:=ArithmeticWorkerRootReset.root_exponent (ArithmeticPairEnvelope.next (log_bound P)) (log_bound P).
Definition root_data P:=ArithmeticBetaRootResources.data (log_bound P) (argument_bound P).
Lemma source_size_rename P f : rename_term f (source_size P)=source_size (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma transport_size_rename P f : rename_term f (transport_size P)=transport_size (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma transport_syntax_rename P f : rename_term f (transport_syntax P)=transport_syntax (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma argument_bound_rename P f : rename_term f (argument_bound P)=argument_bound (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma root_exponent_rename P f : rename_term f (root_exponent P)=root_exponent (rename_parameters f P).
Proof. unfold root_exponent;rewrite ArithmeticWorkerRootReset.root_exponent_rename;reflexivity. Qed.
Lemma root_data_rename P f : rename_term f (root_data P)=root_data (rename_parameters f P).
Proof. unfold root_data;rewrite ArithmeticBetaRootResources.data_rename;reflexivity. Qed.
Lemma root_exponent_subst P f : subst_term f (root_exponent P)=root_exponent (subst_parameters f P).
Proof. unfold root_exponent;rewrite ArithmeticWorkerRootReset.root_exponent_subst;reflexivity. Qed.
Definition conditions P:=And (ArithmeticHereditaryNormalSetup.conditions (source P)) (
 And (ArithmeticHereditaryNaturalitySetup.conditions (transport P)) (
 And (ArithmeticIteratedEnvironmentSetup.conditions (lifts P)) (
 And (model (scope_bound P) (scope_table P) (Succ (scope_bound P))) (
 And (ArithmeticWorkerTransportSyntax.target_model (transport P) (destination_bound P) (destination_table P)) (
 And (ArithmeticPairEnvelope.envelope (log_bound P) (source_size P)) (
 And (Le (ArithmeticHereditaryNormalSetup.syntax_bound (source P)) (transport_syntax P)) (
 And (Le (Succ (Succ (source_size P))) (transport_size P)) (
 And (Le (Succ (Succ (source_size P))) (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))) (
 And (Le (ArithmeticPolynomialWorkerScope.capacity (source_size P)) (scope_bound P)) (
 And (Le (scope_bound P) (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P))) (
 And (Le (ArithmeticPolynomialWorkerOutput.output_limit (scope_bound P)) (transport_size P)) (
 And (Le (ArithmeticPolynomialWorkerOutput.composite_query (transport P)) (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P))) (
 And (Le (ArithmeticWorkerTransportSyntax.replacement_limit (transport P)) (destination_bound P)) (
 And (Le (ArithmeticWorkerTransportResults.application_limit (transport P)) (destination_bound P)) (
 And (Le (ArithmeticWorkerTransportResults.substitution_limit (transport P)) (destination_bound P)) (
 And (Le (ArithmeticHereditaryNaturalitySetup.lookup_bound (transport P)) (destination_bound P)) (
 And (Le (transport_size P) (destination_bound P)) (
 And (Le (invoke Scope [(transport_size P);(transport_size P)]) (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P))) (
 And (Le (transport_syntax P) (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))) (
 And (Le (transport_size P) (ArithmeticIteratedEnvironmentSetup.source_bound (lifts P))) (
 And (Le (ArithmeticEnvironmentShiftRecovery.syntax_limit (transport_size P)) (transport_syntax P)) (
 And (Le (Exp (ArithmeticCallEnvelope.level 4 (ArithmeticSourceDepthExport.budget (root_exponent P) (log_bound P)))) (transport_size P)) (
 And (Le (ArithmeticWorkerRootBounds.source_original (source_size P)) (transport_syntax P)) (
 And (Le (ArithmeticWorkerRootBounds.source_worker (source_size P)) (transport_size P)) (
 And (Le (invoke Natural [Zero;Zero]) (transport_syntax P)) (
 And (Le (ArithmeticWorkerRootBounds.variable_head (source_size P)) (transport_syntax P)) (
 And (Le (ArithmeticWorkerRootBounds.scope_head (source_size P)) (transport_size P)) (
 And (Le (Exp (ArithmeticIdentityLogarithmicBounds.logarithm (log_bound P))) (transport_syntax P)) (
 And (Le (ArithmeticSingleEnvironmentBounds.limit (root_data P)) (transport_size P)) (
 And (Le (ArithmeticPolynomialShiftSyntax.capacity (source_size P) (source_size P)) (transport_syntax P)) (
 And (Le (ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit (transport_size P)) (transport_syntax P)) (
 And (Le (Exp (ArithmeticCallEnvelope.level 4 (root_exponent P))) (transport_size P)) (Eq Zero Zero))))))))))))))))))))))))))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula rename_term];repeat first [rewrite ArithmeticHereditaryNormalSetup.conditions_rename|rewrite ArithmeticHereditaryNaturalitySetup.conditions_rename|rewrite ArithmeticIteratedEnvironmentSetup.conditions_rename|rewrite model_rename|rewrite ArithmeticWorkerTransportSyntax.target_model_rename|rewrite ArithmeticCallEnvelope.envelope_rename|rewrite ArithmeticPolynomialWorkerScope.capacity_rename|rewrite ArithmeticPolynomialWorkerOutput.output_limit_rename|rewrite ArithmeticPolynomialWorkerOutput.composite_query_rename|rewrite ArithmeticWorkerTransportSyntax.replacement_limit_rename|rewrite ArithmeticWorkerTransportResults.application_limit_rename|rewrite ArithmeticWorkerTransportResults.substitution_limit_rename|rewrite invoke_rename|rewrite ArithmeticEnvironmentShiftRecovery.syntax_limit_rename|rewrite ArithmeticCallEnvelope.level_rename|rewrite ArithmeticSourceDepthExport.budget_rename|rewrite root_exponent_rename|rewrite ArithmeticWorkerRootBounds.source_original_rename|rewrite ArithmeticWorkerRootBounds.source_worker_rename|rewrite ArithmeticWorkerRootBounds.variable_head_rename|rewrite ArithmeticWorkerRootBounds.scope_head_rename|rewrite ArithmeticIdentityLogarithmicBounds.logarithm_rename|rewrite ArithmeticSingleEnvironmentBounds.limit_rename|rewrite root_data_rename|rewrite ArithmeticPolynomialShiftSyntax.capacity_rename|rewrite ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit_rename];reflexivity. Qed.
Definition source_conditions G P (HM:derives G (conditions P)) : derives G (ArithmeticHereditaryNormalSetup.conditions (source P)).
Proof. eapply and_left;exact HM. Defined.
Definition transport_conditions G P (HM:derives G (conditions P)) : derives G (ArithmeticHereditaryNaturalitySetup.conditions (transport P)).
Proof. eapply and_left;do 1 eapply and_right;exact HM. Defined.
Definition lift_conditions G P (HM:derives G (conditions P)) : derives G (ArithmeticIteratedEnvironmentSetup.conditions (lifts P)).
Proof. eapply and_left;do 2 eapply and_right;exact HM. Defined.
Definition scope_model G P (HM:derives G (conditions P)) : derives G (model (scope_bound P) (scope_table P) (Succ (scope_bound P))).
Proof. eapply and_left;do 3 eapply and_right;exact HM. Defined.
Definition destination_model G P (HM:derives G (conditions P)) : derives G (ArithmeticWorkerTransportSyntax.target_model (transport P) (destination_bound P) (destination_table P)).
Proof. eapply and_left;do 4 eapply and_right;exact HM. Defined.
Definition source_envelope G P (HM:derives G (conditions P)) : derives G (ArithmeticPairEnvelope.envelope (log_bound P) (source_size P)).
Proof. eapply and_left;do 5 eapply and_right;exact HM. Defined.
Definition source_syntax_include G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound (source P)) (transport_syntax P)).
Proof. eapply and_left;do 6 eapply and_right;exact HM. Defined.
Definition source_ambient_cover G P (HM:derives G (conditions P)) : derives G (Le (Succ (Succ (source_size P))) (transport_size P)).
Proof. eapply and_left;do 7 eapply and_right;exact HM. Defined.
Definition lift_depth_cover G P (HM:derives G (conditions P)) : derives G (Le (Succ (Succ (source_size P))) (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))).
Proof. eapply and_left;do 8 eapply and_right;exact HM. Defined.
Definition source_scope_cover G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticPolynomialWorkerScope.capacity (source_size P)) (scope_bound P)).
Proof. eapply and_left;do 9 eapply and_right;exact HM. Defined.
Definition scope_completion_cover G P (HM:derives G (conditions P)) : derives G (Le (scope_bound P) (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P))).
Proof. eapply and_left;do 10 eapply and_right;exact HM. Defined.
Definition output_cover G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticPolynomialWorkerOutput.output_limit (scope_bound P)) (transport_size P)).
Proof. eapply and_left;do 11 eapply and_right;exact HM. Defined.
Definition composite_cover G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticPolynomialWorkerOutput.composite_query (transport P)) (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P))).
Proof. eapply and_left;do 12 eapply and_right;exact HM. Defined.
Definition replacement_cover G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticWorkerTransportSyntax.replacement_limit (transport P)) (destination_bound P)).
Proof. eapply and_left;do 13 eapply and_right;exact HM. Defined.
Definition application_cover G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticWorkerTransportResults.application_limit (transport P)) (destination_bound P)).
Proof. eapply and_left;do 14 eapply and_right;exact HM. Defined.
Definition substitution_cover G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticWorkerTransportResults.substitution_limit (transport P)) (destination_bound P)).
Proof. eapply and_left;do 15 eapply and_right;exact HM. Defined.
Definition lookup_cover G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticHereditaryNaturalitySetup.lookup_bound (transport P)) (destination_bound P)).
Proof. eapply and_left;do 16 eapply and_right;exact HM. Defined.
Definition destination_cover G P (HM:derives G (conditions P)) : derives G (Le (transport_size P) (destination_bound P)).
Proof. eapply and_left;do 17 eapply and_right;exact HM. Defined.
Definition sort_scope_cover G P (HM:derives G (conditions P)) : derives G (Le (invoke Scope [(transport_size P);(transport_size P)]) (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P))).
Proof. eapply and_left;do 18 eapply and_right;exact HM. Defined.
Definition transport_root_syntax_cover G P (HM:derives G (conditions P)) : derives G (Le (transport_syntax P) (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))).
Proof. eapply and_left;do 19 eapply and_right;exact HM. Defined.
Definition transport_root_worker_cover G P (HM:derives G (conditions P)) : derives G (Le (transport_size P) (ArithmeticIteratedEnvironmentSetup.source_bound (lifts P))).
Proof. eapply and_left;do 20 eapply and_right;exact HM. Defined.
Definition root_shift_syntax_cover G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticEnvironmentShiftRecovery.syntax_limit (transport_size P)) (transport_syntax P)).
Proof. eapply and_left;do 21 eapply and_right;exact HM. Defined.
Definition root_shift_worker_cover G P (HM:derives G (conditions P)) : derives G (Le (Exp (ArithmeticCallEnvelope.level 4 (ArithmeticSourceDepthExport.budget (root_exponent P) (log_bound P)))) (transport_size P)).
Proof. eapply and_left;do 22 eapply and_right;exact HM. Defined.
Definition source_lift_original_cover G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticWorkerRootBounds.source_original (source_size P)) (transport_syntax P)).
Proof. eapply and_left;do 23 eapply and_right;exact HM. Defined.
Definition source_lift_worker_cover G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticWorkerRootBounds.source_worker (source_size P)) (transport_size P)).
Proof. eapply and_left;do 24 eapply and_right;exact HM. Defined.
Definition numeric_zero_cover G P (HM:derives G (conditions P)) : derives G (Le (invoke Natural [Zero;Zero]) (transport_syntax P)).
Proof. eapply and_left;do 25 eapply and_right;exact HM. Defined.
Definition source_variable_cover G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticWorkerRootBounds.variable_head (source_size P)) (transport_syntax P)).
Proof. eapply and_left;do 26 eapply and_right;exact HM. Defined.
Definition source_lift_scope_cover G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticWorkerRootBounds.scope_head (source_size P)) (transport_size P)).
Proof. eapply and_left;do 27 eapply and_right;exact HM. Defined.
Definition beta_identity_cover G P (HM:derives G (conditions P)) : derives G (Le (Exp (ArithmeticIdentityLogarithmicBounds.logarithm (log_bound P))) (transport_syntax P)).
Proof. eapply and_left;do 28 eapply and_right;exact HM. Defined.
Definition beta_worker_cover G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticSingleEnvironmentBounds.limit (root_data P)) (transport_size P)).
Proof. eapply and_left;do 29 eapply and_right;exact HM. Defined.
Definition beta_shift_cover G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticPolynomialShiftSyntax.capacity (source_size P) (source_size P)) (transport_syntax P)).
Proof. eapply and_left;do 30 eapply and_right;exact HM. Defined.
Definition beta_scope_cover G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit (transport_size P)) (transport_syntax P)).
Proof. eapply and_left;do 31 eapply and_right;exact HM. Defined.
Definition initial_lift_cover G P (HM:derives G (conditions P)) : derives G (Le (Exp (ArithmeticCallEnvelope.level 4 (root_exponent P))) (transport_size P)).
Proof. eapply and_left;do 32 eapply and_right;exact HM. Defined.
End ArithmeticBoundedWorkerSetup.
Print Assumptions ArithmeticBoundedWorkerSetup.conditions_rename.
