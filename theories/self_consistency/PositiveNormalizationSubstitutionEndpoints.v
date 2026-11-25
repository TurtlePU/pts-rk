(** Both checking endpoints of every native successful stage-zero history.
    Open the three checking algebras before folding the four history families.
    Each opened predicate has the exact U4 history motive. No rank-16
    endpoint trace is assumed or used as that motive.

    Source checking is reconstructed at true. The selected atomic result
    changes family, and its output uses the independent replacement check.
    Weak-head endpoints retain their actual targets and raw beta squares.
    This gives uniform conditional consumers, not history admission. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From PTSrk.SelfConsistency Require Import PositiveNormalizationNativeTrace
  PositiveNormalizationNativeSubstitution
  NamedDependentInstantiation SortedLambdaCheck.
Import ListNotations.

Module PositiveNormalizationSubstitutionEndpoints.
Import CommonCodes Core PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.

Definition pick (target:bool) a b := NVar(if target then b else a).
Definition answer (target:bool) i :=
  if target then NVar i else GuardedTables.GuardedTables.T.
Definition checking_kind (target:bool) k := match k with
 |HN=>PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN
 |HA=>PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KA
 |HM=>if target then PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN
      else PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KA
 |HW=>PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KW end.
Definition endpoint_indices target k :=
 [pick target 4 6;pick target 5 7] ++
 (match k with HW=>[pick target 9 10]|_=>[] end) ++ [answer target 8].
Definition motive target k := nlams(indices k)
 (napps(NVar(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.predicate_name
    (checking_kind target k)))(endpoint_indices target k)).
Definition method_term r := NVar(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.method r).

Definition case_body (target:bool) r := match r with
 |hn_atomic=>napps(method_term PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.n_atomic)
   [pick target 24 26;pick target 25 27;answer target 28;NVar 60]
 |hn_selected=>if target then NVar 60 else
   napps(method_term PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.n_atomic)
    [NVar 24;NVar 25;GuardedTables.GuardedTables.T;NVar 60]
 |hn_lambda|ha_product=>
   napps(method_term(if match r with hn_lambda=>true|_=>false end
     then PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.n_lambda
     else PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.a_product))
   [pick target 26 27;pick target 28 29;pick target 30 31;pick target 32 33;
    answer target 34;answer target 35;NVar 60;NVar 61]
 |hn_expand=>napps(method_term PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.n_expand)
   [pick target 24 28;pick target 25 29;pick target 26 30;pick target 27 31;
    answer target 32;answer target 33;NVar 60;NVar 61]
 |ha_sort=>napps(method_term PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.a_sort)[NVar 24]
 |ha_other=>napps(method_term PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.a_variable)
   [pick target 24 25]
 |hm_selected=>if target then
   PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.use(NVar 52)
   else napps(method_term PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.a_variable)[NVar 20]
 |ha_application=>napps(method_term PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.a_application)
   [pick target 24 25;pick target 26 27;pick target 28 29;pick target 30 31;
    answer target 32;answer target 33;NVar 60;NVar 61]
 |hw_beta=>napps(method_term PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.w_beta)
   [pick target 26 27;pick target 28 29;pick target 30 31;pick target 36 37;
    pick target 32 33;pick target 34 35;answer target 38;answer target 39;
    pick target 53 54;NVar 60;NVar 61]
 |hw_function=>napps(method_term PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.w_function)
   [pick target 24 25;pick target 26 27;pick target 28 29;pick target 30 31;
    answer target 32;NVar 60]
 end.
Definition endpoint_case_with lift target r := nlams
 (args_with lift(motive target HN)(motive target HA)(motive target HM)(motive target HW)r)
 (case_body target r).
Definition endpoint_case := endpoint_case_with lift_family.
Definition inputs_with lift k := indices k ++
 [(11,napps(family_template lift k)(map(fun it=>NVar(fst it))(indices k)))].
Definition inputs := inputs_with lift_family.
Definition endpoint_type_template lift target k := npis(inputs_with lift k)
 (napps(NClosed(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace
   (checking_kind target k)))(endpoint_indices target k)).
Definition endpoint_template lift target k := nlams(inputs_with lift k ++
 PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.fields)
 (napps(NVar 11)([motive target HN;motive target HA;motive target HM;motive target HW]++
   map(endpoint_case_with lift target)rules)).
Definition endpoint_type target k := close(endpoint_type_template lift_family target k)
 (ltac:(destruct target,k;reflexivity)).
Definition endpoint target k := close(endpoint_template lift_family target k)
 (ltac:(destruct target,k;reflexivity)).

Lemma fill_endpoint_type_template target k :
 NamedTemplates.NamedTemplates.substitute_named 1100 lift_value
  (endpoint_type_template(NVar 1100)target k)=endpoint_type_template lift_family target k.
Proof. destruct target,k;reflexivity. Qed.
Lemma fill_endpoint_template target k :
 NamedTemplates.NamedTemplates.substitute_named 1100 lift_value
  (endpoint_template(NVar 1100)target k)=endpoint_template lift_family target k.
Proof. destruct target,k;reflexivity. Qed.

Lemma open_endpoint_type_sorted target k : Typed(ε & lift_type)
 (open_term(endpoint_type_template(NVar 1100)target k))(𝓤 19).
Proof. destruct target,k;RkCheck.certify_with 32768. Qed.
Theorem endpoint_type_sorted target k : Typed ε(endpoint_type target k)(𝓤 19).
Proof.
 eapply(NamedDependentInstantiation.NamedDependentInstantiation.instantiate_closed_dependent
  (endpoint_type_template(NVar 1100)target k)(NSort 19)1100 lift_value lift_type
  (open_term(endpoint_type_template(NVar 1100)target k))(𝓤 19)).
 - apply open_assembled;destruct target,k;lazy;reflexivity.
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
 - destruct target,k;vm_compute;reflexivity.
Qed.
Theorem endpoint_typed target k : Typed ε(endpoint target k)(endpoint_type target k).
Proof.
 eapply(NamedDependentInstantiation.NamedDependentInstantiation.instantiate_closed_dependent
  (endpoint_template(NVar 1100)target k)(endpoint_type_template(NVar 1100)target k)
  1100 lift_value lift_type
  (open_term(endpoint_template(NVar 1100)target k))
  (open_term(endpoint_type_template(NVar 1100)target k))).
 - apply open_assembled;destruct target,k;lazy;reflexivity.
 - apply open_assembled;destruct target,k;lazy;reflexivity.
 - rewrite fill_endpoint_template,NamedTemplates.NamedTemplates.assemble_evaluate.
   apply NamedTemplates.NamedTemplates.close_evaluate.
 - rewrite fill_endpoint_type_template,NamedTemplates.NamedTemplates.assemble_evaluate.
   apply NamedTemplates.NamedTemplates.close_evaluate.
 - exact(PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.trace_sorted
     PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN).
 - apply open_endpoint_typed.
Qed.

End PositiveNormalizationSubstitutionEndpoints.
Print Assumptions PositiveNormalizationSubstitutionEndpoints.endpoint_type_sorted.
Print Assumptions PositiveNormalizationSubstitutionEndpoints.endpoint_typed.
