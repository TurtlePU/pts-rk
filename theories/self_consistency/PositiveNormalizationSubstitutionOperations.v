(** Successful joint histories derive the independent original annotated
    source-substitution relation at their actual returned term codes. Weak-head
    histories additionally derive substitution of their literal targets.
    The beta square is independently checked raw operation data, not a supplied
    output checking/validity theorem. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes PositiveNormalizationNativeTrace
  PositiveNormalizationNativeSubstitution PositiveNormalizationLiftEndpoints
  SortedLambdaCheck NamedBeta.
Import ListNotations.

Module PositiveNormalizationSubstitutionOperations.
Import CommonCodes Core Structural PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.

Definition Unit := PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.lift_unit.
Definition Star := PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.lift_star.
Definition opened k u t t' := napps(NVar 800)[k;u;t;t'].
Definition source_motive k := nlams(indices k)
 (opened(NVar 0)(NVar 1)(NVar 4)(NVar 6)).
Definition old_use := ResourceSourceSubstitution.ResourceSourceSubstitution.use_subst.
Definition replacement_lift lifter := napps lifter
 [PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.Atom NZero;
  NVar 21;NVar 25;NVar 22;NVar 23;NVar 51].
Definition binder_body lifter (product:bool) annotation body := napps(NVar(if product then 804 else 805))
 [NVar 20;NVar 24;NVar 21;NVar 25;NVar 26;NVar 27;NVar 28;NVar 29;
  NVar 50;replacement_lift lifter;annotation;body].
Definition application f f' x x' hf hx := napps(NVar 806)
 [NVar 20;NVar 21;f;f';x;x';hf;hx].
Definition source_body lifter r := match r with
 |hn_atomic|hn_selected|hn_expand=>NVar 60
 |hn_lambda=>binder_body lifter false(NVar 60)(NVar 61)
 |ha_product=>binder_body lifter true(NVar 60)(NVar 61)
 |ha_sort=>napps(NVar 801)[NVar 20;NVar 21;NVar 24;NVar 50]
 |ha_other=>napps(NVar 803)[NVar 20;NVar 21;NVar 24;NVar 25;NVar 50]
 |hm_selected=>napps(NVar 802)[NVar 20;NVar 21;NVar 50;NVar 51]
 |ha_application=>application(NVar 24)(NVar 25)(NVar 26)(NVar 27)(NVar 60)(NVar 61)
 |hw_beta=>application
   (PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.Binary TLam(NVar 26)(NVar 28))
   (PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.Binary TLam(NVar 27)(NVar 29))
   (NVar 30)(NVar 31)(binder_body lifter false(NVar 60)(old_use(NVar 52)))(NVar 61)
 |hw_function=>application(NVar 24)(NVar 25)(NVar 26)(NVar 27)(NVar 60)(old_use(NVar 50))
 end.
Definition source_case lift lifter r := nlams
 (args_with lift(source_motive HN)(source_motive HA)(source_motive HM)(source_motive HW)r)
 (source_body lifter r).
Definition inputs_with lift k := indices k++[(11,napps(family_template lift k)
 (map(fun it=>NVar(fst it))(indices k)))].
Definition inputs := inputs_with lift_family.
Definition source_type_template lift k := npis(inputs_with lift k)(Subst(NVar 0)(NVar 1)(NVar 4)(NVar 6)).
Definition source_template lift lifter k := nlams(inputs_with lift k++ResourceSourceSubstitution.ResourceSourceSubstitution.fields)
 (napps(NVar 11)([source_motive HN;source_motive HA;source_motive HM;source_motive HW]++
  map(source_case lift lifter)rules)).
Definition source_type k := close(source_type_template lift_family k)(ltac:(destruct k;reflexivity)).

Definition target_motive k := nlams(indices k)(match k with
 |HW=>opened(NVar 0)(NVar 1)(NVar 9)(NVar 10)
 |_=>Unit end).
Definition target_body r := match r with
 |hw_beta=>old_use(NVar 55)
 |hw_function=>application(NVar 30)(NVar 31)(NVar 26)(NVar 27)(NVar 60)(old_use(NVar 50))
 |_=>Star end.
Definition target_case lift r := nlams
 (args_with lift(target_motive HN)(target_motive HA)(target_motive HM)(target_motive HW)r)
 (target_body r).
Definition target_type_template lift := npis(inputs_with lift HW)(Subst(NVar 0)(NVar 1)(NVar 9)(NVar 10)).
Definition target_template lift := nlams(inputs_with lift HW++ResourceSourceSubstitution.ResourceSourceSubstitution.fields)
 (napps(NVar 11)([target_motive HN;target_motive HA;target_motive HM;target_motive HW]++
  map(target_case lift)rules)).
Definition target_type := close(target_type_template lift_family)eq_refl.

(** The two dependent parameters are filled with the literal previously
    proved joint lifting family and its original-Lift consumer. Only their
    small types are checked again; their implementations are reused. *)
Definition lifter_type_template lift := npis
 (PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.indices
    PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN++
  [(7,napps lift(map NVar[0;1;2;3;4]))])
 (ResourceSourceLift.ResourceSourceLift.Lift(NVar 0)(NVar 1)(NVar 2)).
Definition parameters := [(1100,NClosed lift_type);(1101,lifter_type_template(NVar 1100))].
Definition lifter_value := PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.lifted
 PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN.
Definition lifter_type := PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.lifted_type
 PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN.
Definition parameter_values := [lift_value;lifter_value].
Definition parameter_environment := NamedTemplates.NamedTemplates.update
 (NamedTemplates.NamedTemplates.update(NamedTemplates.NamedTemplates.names [])1100 lift_value)1101 lifter_value.
Definition generic_type (target:bool) k := close(npis parameters
 (if target then target_type_template(NVar 1100) else source_type_template(NVar 1100)k))
 (ltac:(destruct target,k;reflexivity)).
Definition generic_term (target:bool) k := close(nlams parameters
 (if target then target_template(NVar 1100) else source_template(NVar 1100)(NVar 1101)k))
 (ltac:(destruct target,k;reflexivity)).
Lemma generic_type_sorted target k : Typed ε(generic_type target k)(𝓤 19).
Proof. destruct target;[RkCheck.certify_with 32768|destruct k;RkCheck.certify_with 32768]. Qed.
Lemma generic_typed target k : Typed ε(generic_term target k)(generic_type target k).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  65536(generic_term target k)ε(generic_type target k)19);
  [constructor|apply generic_type_sorted|].
 destruct target;[vm_compute;reflexivity|destruct k;vm_compute;reflexivity].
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
 - eapply NamedBeta.NamedBeta.named_spine_cons with(U:=lifter_type).
   + rewrite evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate.
   + apply PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.lifted_typed.
   + constructor.
Qed.
Lemma parameter_type_filling (target:bool) k :
 NamedTemplates.NamedTemplates.evaluate
 (if target then target_type_template(NVar 1100)else source_type_template(NVar 1100)k)
 parameter_environment=Some(if target then target_type else source_type k).
Proof.
 unfold parameter_environment;rewrite !evaluate_update_closed.
 destruct target,k;apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Definition source k := NamedBeta.NamedBeta.apply_spine(generic_term false k)parameter_values.
Definition target := NamedBeta.NamedBeta.apply_spine(generic_term true HW)parameter_values.
Theorem source_typed k : Typed ε(source k)(source_type k).
Proof.
 eapply NamedBeta.NamedBeta.named_spine_application;
 [apply parameter_spine|apply NamedTemplates.NamedTemplates.close_evaluate|
  exact(parameter_type_filling false k)|apply generic_typed].
Qed.
Theorem target_typed : Typed ε target target_type.
Proof.
 eapply NamedBeta.NamedBeta.named_spine_application with
  (fields:=parameters)(e:=NamedTemplates.NamedTemplates.names [])
  (final:=parameter_environment)(body:=target_type_template(NVar 1100))
  (F:=generic_type true HW).
 - apply parameter_spine.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - exact(parameter_type_filling true HW).
 - exact(generic_typed true HW).
Qed.
End PositiveNormalizationSubstitutionOperations.
Print Assumptions PositiveNormalizationSubstitutionOperations.source_typed.
Print Assumptions PositiveNormalizationSubstitutionOperations.target_typed.
