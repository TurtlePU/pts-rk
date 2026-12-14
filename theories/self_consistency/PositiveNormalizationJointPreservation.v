(** One native fold proves safety for the mutually recursive positive
    application/substitution history. The source, argument and output Boolean
    guards and truth maps are derived, including selected application.
    Its five motives have exact rank U4; no result guard is an input field. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import PositiveNormalizationJointSignature PositiveNormalizationJointHistory
 PositiveNormalizationApplicationValidity PositiveNormalizationSubstitutionValidity
 PositiveNormalizationNativeValidity NamedBeta SortedLambdaCheck.
Import ListNotations.
Module PositiveNormalizationJointPreservation.
Import CommonCodes Core Structural PositiveNormalizationJointSignature.PositiveNormalizationJointSignature
 PositiveNormalizationJointHistory.PositiveNormalizationJointHistory.
Definition result k:=match k with
 |substitution _=>PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.GP(NVar 3)(NVar 8)
 |application=>PositiveNormalizationApplicationValidity.PositiveNormalizationApplicationValidity.AP(NVar 2)(NVar 5)(NVar 7) end.
Definition motive k:=nlams(indices k)(result k).
Definition guard_type k:=PositiveNormalizationNativeValidity.PositiveNormalizationNativeValidity.guard_type k.
Definition guard_value k:=PositiveNormalizationNativeValidity.PositiveNormalizationNativeValidity.guard k.
Definition case_body gn ga gw r:=match r with
 |base r=>PositiveNormalizationSubstitutionValidity.PositiveNormalizationSubstitutionValidity.case_body gn r
 |selected_application=>napps(NClosed PositiveNormalizationApplicationValidity.PositiveNormalizationApplicationValidity.selected)(map NVar[23;32;33;35;60;61;62])
 |apply_atomic=>napps(NClosed PositiveNormalizationApplicationValidity.PositiveNormalizationApplicationValidity.atomic)
   [NVar 22;NVar 25;napps ga(map NVar[20;21;22;50]);napps gn(map NVar[23;24;25;51])]
 |apply_lambda=>napps(NClosed PositiveNormalizationApplicationValidity.PositiveNormalizationApplicationValidity.lambda_return)
   [NVar 28;NVar 29;NVar 30;napps gn(map NVar[20;24;28;51]);NVar 60]
 |apply_expand=>napps(NClosed PositiveNormalizationApplicationValidity.PositiveNormalizationApplicationValidity.expand_return)
   [NVar 27;NVar 28;NVar 29;NVar 30;napps gw(map NVar[20;23;21;27;50]);NVar 60]
 end.
Definition method_with lift gn ga gw r:=nlams
 (args_with lift(motive(substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HN))(motive(substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HA))
 (motive(substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HM))(motive(substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HW))(motive application)r)
 (case_body gn ga gw r).
Definition inputs_with lift k:=indices k++[(11,napps(family_template lift k)(map(fun it=>NVar(fst it))(indices k)))].
Definition type_template lift k:=npis(inputs_with lift k)(result k).
Definition term_template lift gn ga gw k:=nlams(inputs_with lift k)
 (napps(NVar 11)(map motive families++map(method_with lift gn ga gw)rules)).
Definition package_type k:=close(type_template lift_family k)(ltac:(destruct k as[k|];try destruct k;reflexivity)).
Definition parameters:=[(1100,NClosed lift_type);(1101,NClosed(guard_type PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN));
 (1102,NClosed(guard_type PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KA));(1103,NClosed(guard_type PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KW))].
Definition parameter_values:=[lift_value;guard_value PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN;guard_value PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KA;guard_value PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KW].
Definition parameter_environment:=NamedTemplates.NamedTemplates.update(NamedTemplates.NamedTemplates.update(NamedTemplates.NamedTemplates.update(NamedTemplates.NamedTemplates.update(NamedTemplates.NamedTemplates.names [])
 1100 lift_value)1101(guard_value PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN))1102(guard_value PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KA))1103(guard_value PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KW).
Definition generic_type k:=close(npis parameters(type_template(NVar 1100)k))
 (ltac:(destruct k as[k|];try destruct k;reflexivity)).
Definition generic_term k:=close(nlams parameters(term_template(NVar 1100)(NVar 1101)(NVar 1102)(NVar 1103)k))
 (ltac:(destruct k as[k|];try destruct k;reflexivity)).
Lemma generic_type_sorted k:Typed ε(generic_type k)(𝓤 19).
Proof. destruct k as[k|];try destruct k;RkCheck.certify_with 65536. Qed.
Lemma generic_typed k:Typed ε(generic_term k)(generic_type k).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  131072(generic_term k)ε(generic_type k)19);[constructor|apply generic_type_sorted|].
 destruct k as[k|];try destruct k;vm_compute;reflexivity.
Qed.
Lemma parameter_spine:NamedBeta.NamedBeta.NamedSpine ε parameters(NamedTemplates.NamedTemplates.names [])parameter_values parameter_environment.
Proof.
 unfold parameters,parameter_values,parameter_environment.
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=lift_type).
 - cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity.
 - exact(PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.trace_sorted PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN).
 - eapply NamedBeta.NamedBeta.named_spine_cons with(U:=guard_type PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN).
   + cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity.
   + apply PositiveNormalizationNativeValidity.PositiveNormalizationNativeValidity.guard_typed.
   + eapply NamedBeta.NamedBeta.named_spine_cons with(U:=guard_type PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KA).
     * cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity.
     * apply PositiveNormalizationNativeValidity.PositiveNormalizationNativeValidity.guard_typed.
     * eapply NamedBeta.NamedBeta.named_spine_cons with(U:=guard_type PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KW).
       -- cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity.
       -- apply PositiveNormalizationNativeValidity.PositiveNormalizationNativeValidity.guard_typed.
       -- constructor.
Qed.
Lemma parameter_type_filling k:NamedTemplates.NamedTemplates.evaluate(type_template(NVar 1100)k)parameter_environment=Some(package_type k).
Proof.
 unfold parameter_environment;rewrite !PositiveNormalizationSubstitutionValidity.PositiveNormalizationSubstitutionValidity.evaluate_update_closed.
 destruct k as[k|];try destruct k;apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Definition package k:=NamedBeta.NamedBeta.apply_spine(generic_term k)parameter_values.
Theorem package_typed k:Typed ε(package k)(package_type k).
Proof.
 eapply NamedBeta.NamedBeta.named_spine_application;
 [apply parameter_spine|apply NamedTemplates.NamedTemplates.close_evaluate|apply parameter_type_filling|apply generic_typed].
Qed.
End PositiveNormalizationJointPreservation.
Print Assumptions PositiveNormalizationJointPreservation.package_typed.
