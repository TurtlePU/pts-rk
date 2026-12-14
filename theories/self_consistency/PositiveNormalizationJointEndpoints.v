(** Both actual checking endpoints of every joint native history. Open the
    checking algebra BEFORE folding, so every joint motive has exact rank U4.
    Application source means its supplied function; its target is the literal
    application. No target trace or successful output truth is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From PTSrk.SelfConsistency Require Import PositiveNormalizationJointSignature PositiveNormalizationJointHistory
 PositiveNormalizationSubstitutionEndpoints StructuralCodes NamedDependentInstantiation SortedLambdaCheck.
Import ListNotations.
Module PositiveNormalizationJointEndpoints.
Import CommonCodes Core PositiveNormalizationJointSignature.PositiveNormalizationJointSignature
 PositiveNormalizationJointHistory.PositiveNormalizationJointHistory.
Definition checking_kind target k:=match k with
 |substitution k=>PositiveNormalizationSubstitutionEndpoints.PositiveNormalizationSubstitutionEndpoints.checking_kind target k|application=>PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN end.
Definition endpoint_indices target k:=match k with
 |substitution k=>PositiveNormalizationSubstitutionEndpoints.PositiveNormalizationSubstitutionEndpoints.endpoint_indices target k
 |application=>if target then [PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.Binary TApp(NVar 0)(NVar 3);NVar 6;NVar 7]
 else map NVar[0;1;2] end.
Definition motive target k:=nlams(indices k)
 (napps(NVar(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.predicate_name(checking_kind target k)))(endpoint_indices target k)).
Definition method_term r:=NVar(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.method r).
Definition given h:=PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.use(NVar h).
Definition case_body target r:=match r with
 |base r=>PositiveNormalizationSubstitutionEndpoints.PositiveNormalizationSubstitutionEndpoints.case_body target r
 |selected_application=>if target then NVar 62 else
   napps(method_term PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.a_application)[NVar 24;NVar 26;NVar 28;NVar 30;GuardedTables.GuardedTables.T;GuardedTables.GuardedTables.T;NVar 60;NVar 61]
 |apply_atomic=>if target then
   napps(method_term PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.n_atomic)[PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.Binary TApp(NVar 20)(NVar 23);
    PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.Binary TApp(NVar 21)(NVar 24);PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.And(NVar 22)(NVar 25);
    napps(method_term PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.a_application)[NVar 20;NVar 23;NVar 21;NVar 24;NVar 22;NVar 25;given 50;given 51]]
   else napps(method_term PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.n_atomic)[NVar 20;NVar 21;NVar 22;given 50]
 |apply_lambda=>if target then
   napps(method_term PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.n_expand)[PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.Binary TApp(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.Binary TLam(NVar 20)(NVar 21))(NVar 22);
    PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.Binary SContract(NVar 24)(NVar 26);NVar 23;NVar 27;PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.And(NVar 28)(NVar 29);NVar 30;
    napps(method_term PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.w_beta)[NVar 20;NVar 21;NVar 22;NVar 23;NVar 24;NVar 26;NVar 28;NVar 29;NVar 50;given 51;given 52];NVar 60]
   else napps(method_term PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.n_lambda)[NVar 20;NVar 21;NVar 24;NVar 25;NVar 28;GuardedTables.GuardedTables.T;given 51;NVar 60]
 |apply_expand=>if target then
   napps(method_term PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.n_expand)[PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.Binary TApp(NVar 20)(NVar 22);
    PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.Unary SAppLeft(NVar 23);PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.Binary TApp(NVar 21)(NVar 22);NVar 26;NVar 27;NVar 30;
    napps(method_term PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.w_function)[NVar 20;NVar 22;NVar 23;NVar 21;NVar 27;given 50];NVar 60]
   else napps(method_term PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.n_expand)[NVar 20;NVar 23;NVar 21;NVar 24;NVar 27;NVar 28;given 50;NVar 60]
 end.
Definition endpoint_case_with lift target r:=nlams
 (args_with lift(motive target(substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HN))(motive target(substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HA))
 (motive target(substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HM))(motive target(substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HW))(motive target application)r)
 (case_body target r).
Definition inputs_with lift k:=indices k++[(11,napps(family_template lift k)(map(fun it=>NVar(fst it))(indices k)))].
Definition endpoint_type_template lift target k:=npis(inputs_with lift k)
 (napps(NClosed(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace(checking_kind target k)))(endpoint_indices target k)).
Definition endpoint_template lift target k:=nlams(inputs_with lift k++PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.fields)
 (napps(NVar 11)(map(motive target)families++map(endpoint_case_with lift target)rules)).
Definition endpoint_type target k:=close(endpoint_type_template lift_family target k)
 (ltac:(destruct target;destruct k as[k|];try destruct k;reflexivity)).
Definition endpoint target k:=close(endpoint_template lift_family target k)
 (ltac:(destruct target;destruct k as[k|];try destruct k;reflexivity)).
Lemma fill_endpoint_type_template target k :
 NamedTemplates.NamedTemplates.substitute_named 1100 lift_value
  (endpoint_type_template(NVar 1100)target k)=endpoint_type_template lift_family target k.
Proof. destruct target;destruct k as[k|];try destruct k;reflexivity. Qed.
Lemma fill_endpoint_template target k :
 NamedTemplates.NamedTemplates.substitute_named 1100 lift_value
  (endpoint_template(NVar 1100)target k)=endpoint_template lift_family target k.
Proof. destruct target;destruct k as[k|];try destruct k;reflexivity. Qed.

Lemma open_endpoint_type_sorted target k : Typed(ε & lift_type)
 (open_term(endpoint_type_template(NVar 1100)target k))(𝓤 19).
Proof. destruct target;destruct k as[k|];try destruct k;RkCheck.certify_with 32768. Qed.
Theorem endpoint_type_sorted target k : Typed ε(endpoint_type target k)(𝓤 19).
Proof.
 eapply(NamedDependentInstantiation.NamedDependentInstantiation.instantiate_closed_dependent
  (endpoint_type_template(NVar 1100)target k)(NSort 19)1100 lift_value lift_type
  (open_term(endpoint_type_template(NVar 1100)target k))(𝓤 19)).
 - apply open_assembled;destruct target;destruct k as[k|];try destruct k;lazy;reflexivity.
 - reflexivity.
 - rewrite fill_endpoint_type_template,NamedTemplates.NamedTemplates.assemble_evaluate.
   apply NamedTemplates.NamedTemplates.close_evaluate.
 - reflexivity.
 - exact(PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.trace_sorted
     PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN).
 - apply open_endpoint_type_sorted.
Qed.
Lemma open_endpoint_typed target k : Typed(ε & lift_type)
 (open_term(endpoint_template(NVar 1100)target k))
 (open_term(endpoint_type_template(NVar 1100)target k)).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  65536(open_term(endpoint_template(NVar 1100)target k))(ε & lift_type)
  (open_term(endpoint_type_template(NVar 1100)target k))19).
 - apply(Preservation.wf_cons 4);[constructor|].
   exact(PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.trace_type_sorted
     PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN).
 - apply open_endpoint_type_sorted.
 - destruct target;destruct k as[k|];try destruct k;vm_compute;reflexivity.
Qed.
Theorem endpoint_typed target k : Typed ε(endpoint target k)(endpoint_type target k).
Proof.
 eapply(NamedDependentInstantiation.NamedDependentInstantiation.instantiate_closed_dependent
  (endpoint_template(NVar 1100)target k)(endpoint_type_template(NVar 1100)target k)
  1100 lift_value lift_type
  (open_term(endpoint_template(NVar 1100)target k))
  (open_term(endpoint_type_template(NVar 1100)target k))).
 - apply open_assembled;destruct target;destruct k as[k|];try destruct k;lazy;reflexivity.
 - apply open_assembled;destruct target;destruct k as[k|];try destruct k;lazy;reflexivity.
 - rewrite fill_endpoint_template,NamedTemplates.NamedTemplates.assemble_evaluate.
   apply NamedTemplates.NamedTemplates.close_evaluate.
 - rewrite fill_endpoint_type_template,NamedTemplates.NamedTemplates.assemble_evaluate.
   apply NamedTemplates.NamedTemplates.close_evaluate.
 - exact(PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.trace_sorted
     PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN).
 - apply open_endpoint_typed.
Qed.

End PositiveNormalizationJointEndpoints.
Print Assumptions PositiveNormalizationJointEndpoints.endpoint_type_sorted.
Print Assumptions PositiveNormalizationJointEndpoints.endpoint_typed.
