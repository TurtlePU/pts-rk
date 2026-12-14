(** A single fold of every successful native stage-zero history constructs
    both Boolean guards and the low implication from replacement truth to
    output truth. No recursive output guard or validity is supplied.
    Source checking is separately derived from successful execution shapes. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import PositiveNormalizationNativeSubstitution
  PositiveNormalizationNativeTrace PositiveNormalizationNativeValidity
  PositiveNormalizationGuardedPreservation SortedLambdaCheck NamedBeta.
Import ListNotations.

Module PositiveNormalizationSubstitutionValidity.
Import CommonCodes Core Structural PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.

Definition GP := PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.GP.
Definition motive k := nlams(indices k)(GP(NVar 3)(NVar 8)).
Definition guard_value := PositiveNormalizationNativeValidity.PositiveNormalizationNativeValidity.guard
 PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN.
Definition guard_type := PositiveNormalizationNativeValidity.PositiveNormalizationNativeValidity.guard_type
 PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN.
Definition replacement_guard guard h := napps guard[NVar 21;NVar 22;NVar 23;NVar h].
Definition join x y := napps
 (NClosed PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.conjunction)
 [NVar 23;NVar x;NVar y;NVar 60;NVar 61].
Definition case_body guard r := match r with
 |hn_atomic|hn_selected|hw_function=>NVar 60
 |hn_lambda|ha_product=>join 34 35
 |hn_expand|ha_application=>join 32 33
 |hw_beta=>join 38 39
 |ha_sort|ha_other=>napps
   (NClosed PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.true_leaf)
   [NVar 23;replacement_guard guard 51]
 |hm_selected=>napps
   (NClosed PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.identity)
   [NVar 23;replacement_guard guard 52]
 end.
Definition case_with lift guard r := nlams(args_with lift(motive HN)(motive HA)(motive HM)(motive HW)r)(case_body guard r).
Definition inputs_with lift k := indices k++[(11,napps(family_template lift k)(map(fun it=>NVar(fst it))(indices k)))].
Definition inputs := inputs_with lift_family.
Definition type_template lift k := npis(inputs_with lift k)(GP(NVar 3)(NVar 8)).
Definition term_template lift guard k := nlams(inputs_with lift k)
 (napps(NVar 11)([motive HN;motive HA;motive HM;motive HW]++map(case_with lift guard)rules)).
Definition package_type k := close(type_template lift_family k)(ltac:(destruct k;reflexivity)).
Definition parameters := [(1100,NClosed lift_type);(1101,NClosed guard_type)].
Definition parameter_values := [lift_value;guard_value].
Definition parameter_environment := NamedTemplates.NamedTemplates.update
 (NamedTemplates.NamedTemplates.update(NamedTemplates.NamedTemplates.names [])1100 lift_value)1101 guard_value.
Definition generic_type k := close(npis parameters(type_template(NVar 1100)k))(ltac:(destruct k;reflexivity)).
Definition generic_term k := close(nlams parameters(term_template(NVar 1100)(NVar 1101)k))
 (ltac:(destruct k;reflexivity)).
Lemma generic_type_sorted k : Typed ε(generic_type k)(𝓤 19).
Proof. destruct k;RkCheck.certify_with 32768. Qed.
Lemma generic_typed k : Typed ε(generic_term k)(generic_type k).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  65536(generic_term k)ε(generic_type k)19);
  [constructor|apply generic_type_sorted|].
 destruct k;vm_compute;reflexivity.
Qed.
Lemma evaluate_update_closed t x c(e:NamedTemplates.NamedTemplates.environment 0) :
 NamedTemplates.NamedTemplates.evaluate t(NamedTemplates.NamedTemplates.update e x c)=
 NamedTemplates.NamedTemplates.evaluate(NamedTemplates.NamedTemplates.substitute_named x c t)e.
Proof. rewrite NamedTemplates.NamedTemplates.evaluate_substitute_named,lift_closed_zero;reflexivity. Qed.
Lemma parameter_spine : NamedBeta.NamedBeta.NamedSpine ε parameters
 (NamedTemplates.NamedTemplates.names [])parameter_values parameter_environment.
Proof.
 unfold parameters,parameter_values,parameter_environment.
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=lift_type).
 - cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity.
 - exact(PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.trace_sorted
     PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN).
 - eapply NamedBeta.NamedBeta.named_spine_cons with(U:=guard_type).
   + cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity.
   + apply PositiveNormalizationNativeValidity.PositiveNormalizationNativeValidity.guard_typed.
   + constructor.
Qed.
Lemma parameter_type_filling k : NamedTemplates.NamedTemplates.evaluate
 (type_template(NVar 1100)k)parameter_environment=Some(package_type k).
Proof.
 unfold parameter_environment;rewrite !evaluate_update_closed.
 destruct k;apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Definition package k := NamedBeta.NamedBeta.apply_spine(generic_term k)parameter_values.
Theorem package_typed k : Typed ε(package k)(package_type k).
Proof.
 eapply NamedBeta.NamedBeta.named_spine_application;
 [apply parameter_spine|apply NamedTemplates.NamedTemplates.close_evaluate|
  apply parameter_type_filling|apply generic_typed].
Qed.

(** Apply the already-proved GP source_guard, target_guard and preservation
    consumers to this package. Repeated wrappers would reprove the same
    projections for each history family; the package contains precisely their
    proved premises at the actual replacement and output answers. *)
End PositiveNormalizationSubstitutionValidity.
Print Assumptions PositiveNormalizationSubstitutionValidity.package_typed.
