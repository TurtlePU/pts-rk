(** Actual joint history constructors. Isolate the expensive generic calculation from the specialization lemmas. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import PositiveNormalizationJointSignature
 PositiveNormalizationNativeTrace NamedDependentInstantiation SortedLambdaCheck.
Import ListNotations.
Module PositiveNormalizationJointConstructors.
Import CommonCodes Core Structural PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace
 PositiveNormalizationJointSignature.PositiveNormalizationJointSignature.
Lemma all_constructor_typed r:Typed extra_context
 (open_named[1103;1102;1101;1100](constructor_template_with_all(NVar 1100)(NVar 1101)(NVar 1102)(NVar 1103)r))
 (open_named[1103;1102;1101;1100](constructor_type_template_with_all(NVar 1100)(NVar 1101)(NVar 1102)(NVar 1103)r)).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  65536(open_named[1103;1102;1101;1100](constructor_template_with_all(NVar 1100)(NVar 1101)(NVar 1102)(NVar 1103)r))
  extra_context
  (open_named[1103;1102;1101;1100](constructor_type_template_with_all(NVar 1100)(NVar 1101)(NVar 1102)(NVar 1103)r))(constructor_rank r));
 [apply extra_context_wf|apply all_constructor_type_sorted|].
 destruct r as[r| | | |];try destruct r;time vm_compute;reflexivity.
Qed.
Lemma generic_constructor_typed r : Typed(ε & lift_type & lift_closed normal_type)
 (open2_term(constructor_template_with_families(NVar 1100)(NVar 1101)r))
 (open2_term(constructor_type_template_with_families(NVar 1100)(NVar 1101)r)).
Proof. apply specialize_constructor,all_constructor_typed. Qed.
Lemma open_constructor_typed r : Typed(ε & lift_type)
 (open_term(constructor_template(NVar 1100)r))(open_term(constructor_type_template(NVar 1100)r)).
Proof.
 eapply(NamedDependentInstantiation.NamedDependentInstantiation.instantiate_closed_context
  [1100](ε & lift_type)(constructor_template_with_families(NVar 1100)(NVar 1101)r)
  (constructor_type_template_with_families(NVar 1100)(NVar 1101)r)1101 normal_value normal_type
  (open2_term(constructor_template_with_families(NVar 1100)(NVar 1101)r))
  (open2_term(constructor_type_template_with_families(NVar 1100)(NVar 1101)r))).
 - apply open2_assembled;destruct r as[r| | | |];try destruct r;lazy;reflexivity.
 - apply open2_assembled;destruct r as[r| | | |];try destruct r;lazy;reflexivity.
 - rewrite fill_normal_constructor_template;apply open_assembled;destruct r as[r| | | |];try destruct r;lazy;reflexivity.
 - rewrite fill_normal_constructor_type_template;apply open_assembled;destruct r as[r| | | |];try destruct r;lazy;reflexivity.
 - exact(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace_sorted KN).
 - apply generic_constructor_typed.
Qed.
Theorem constructor_typed r : Typed ε(constructor r)(constructor_type r).
Proof.
 eapply(NamedDependentInstantiation.NamedDependentInstantiation.instantiate_closed_dependent
  (constructor_template(NVar 1100)r)(constructor_type_template(NVar 1100)r)1100 lift_value lift_type
  (open_term(constructor_template(NVar 1100)r))(open_term(constructor_type_template(NVar 1100)r))).
 - apply open_assembled;destruct r as[r| | | |];try destruct r;lazy;reflexivity.
 - apply open_assembled;destruct r as[r| | | |];try destruct r;lazy;reflexivity.
 - rewrite fill_constructor_template,NamedTemplates.NamedTemplates.assemble_evaluate.
   apply NamedTemplates.NamedTemplates.close_evaluate.
 - rewrite fill_constructor_type_template,NamedTemplates.NamedTemplates.assemble_evaluate.
   apply NamedTemplates.NamedTemplates.close_evaluate.
 - exact(PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.trace_sorted KN).
 - apply open_constructor_typed.
Qed.
End PositiveNormalizationJointConstructors.
Print Assumptions PositiveNormalizationJointConstructors.constructor_typed.
