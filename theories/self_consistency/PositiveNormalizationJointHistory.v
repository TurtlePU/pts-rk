(** Closed joint history families and constructor types, specialized by original substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import PositiveNormalizationJointSignature
 PositiveNormalizationNativeTrace NamedDependentInstantiation SortedLambdaCheck.
Import ListNotations.
Module PositiveNormalizationJointHistory.
Import CommonCodes Core Structural PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace
 PositiveNormalizationJointSignature.PositiveNormalizationJointSignature.
Theorem history_type_sorted k : Typed ε(history_type k)(𝓤 4).
Proof. destruct k as[k|];try destruct k;RkCheck.certify_with 4096. Qed.
Lemma generic_history_sorted k : Typed(ε & lift_type & lift_closed normal_type)
 (open2_term(family_template_with_families(NVar 1100)(NVar 1101)k))(lift_closed(history_type k)).
Proof. apply specialize_history,all_history_sorted. Qed.
Lemma open_history_sorted k : Typed(ε & lift_type)
 (open_term(family_template(NVar 1100)k))(lift_closed(history_type k)).
Proof.
 eapply(NamedDependentInstantiation.NamedDependentInstantiation.instantiate_closed_context
  [1100](ε & lift_type)(family_template_with_families(NVar 1100)(NVar 1101)k)
  (NClosed(history_type k))1101 normal_value normal_type
  (open2_term(family_template_with_families(NVar 1100)(NVar 1101)k))(lift_closed(history_type k))).
 - apply open2_assembled;destruct k as[k|];try destruct k;lazy;reflexivity.
 - reflexivity.
 - rewrite fill_normal_family_template;apply open_assembled;destruct k as[k|];try destruct k;lazy;reflexivity.
 - reflexivity.
 - exact(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace_sorted KN).
 - apply generic_history_sorted.
Qed.
Theorem history_sorted k : Typed ε(history k)(history_type k).
Proof.
 eapply(NamedDependentInstantiation.NamedDependentInstantiation.instantiate_closed_dependent
  (family_template(NVar 1100)k)(NClosed(history_type k))1100 lift_value lift_type
  (open_term(family_template(NVar 1100)k))(lift_closed(history_type k))).
 - apply open_assembled;destruct k as[k|];try destruct k;lazy;reflexivity.
 - reflexivity.
 - rewrite fill_family_template,NamedTemplates.NamedTemplates.assemble_evaluate.
   apply NamedTemplates.NamedTemplates.close_evaluate.
 - change (Some (lift_closed (history_type k)) = Some (history_type k)).
   now rewrite Structural.lift_closed_zero.
 - exact(PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.trace_sorted KN).
 - apply open_history_sorted.
Qed.
Lemma generic_constructor_type_sorted r : Typed(ε & lift_type & lift_closed normal_type)
 (open2_term(constructor_type_template_with_families(NVar 1100)(NVar 1101)r))(𝓤(constructor_rank r)).
Proof. apply specialize_constructor_type,all_constructor_type_sorted. Qed.
Lemma open_constructor_type_sorted r : Typed(ε & lift_type)
 (open_term(constructor_type_template(NVar 1100)r))(𝓤(constructor_rank r)).
Proof.
 eapply(NamedDependentInstantiation.NamedDependentInstantiation.instantiate_closed_context
  [1100](ε & lift_type)(constructor_type_template_with_families(NVar 1100)(NVar 1101)r)
  (NSort(constructor_rank r))1101 normal_value normal_type
  (open2_term(constructor_type_template_with_families(NVar 1100)(NVar 1101)r))(𝓤(constructor_rank r))).
 - apply open2_assembled;destruct r as[r| | | |];try destruct r;lazy;reflexivity.
 - reflexivity.
 - rewrite fill_normal_constructor_type_template;apply open_assembled;destruct r as[r| | | |];try destruct r;lazy;reflexivity.
 - reflexivity.
 - exact(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace_sorted KN).
 - apply generic_constructor_type_sorted.
Qed.
Theorem constructor_type_sorted r : Typed ε(constructor_type r)(𝓤(constructor_rank r)).
Proof.
 eapply(NamedDependentInstantiation.NamedDependentInstantiation.instantiate_closed_dependent
  (constructor_type_template(NVar 1100)r)(NSort(constructor_rank r))1100 lift_value lift_type
  (open_term(constructor_type_template(NVar 1100)r))(𝓤(constructor_rank r))).
 - apply open_assembled;destruct r as[r| | | |];try destruct r;lazy;reflexivity.
 - reflexivity.
 - rewrite fill_constructor_type_template,NamedTemplates.NamedTemplates.assemble_evaluate.
   apply NamedTemplates.NamedTemplates.close_evaluate.
 - reflexivity.
 - exact(PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.trace_sorted KN).
 - apply open_constructor_type_sorted.
Qed.
End PositiveNormalizationJointHistory.
Print Assumptions PositiveNormalizationJointHistory.history_sorted.
Print Assumptions PositiveNormalizationJointHistory.constructor_type_sorted.
