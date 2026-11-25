(** Forward validity and guard reentry for the actual two-occurrence graphs.
    Every leaf guard is derived from the independent graph/type/comparison
    evidence. Self-comparison truth and Expr.Gen are not premises. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation Reduction AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisDuplicateNative ResourceAnalysisValidity
 ResourceAnalysisValidityTypes ResourceComparisonGuards ResourceDuplicateResidual NamedTemplates NamedBeta SortedLambdaCheck.
Import ListNotations.
From PTSrk.SelfConsistency Require Import ResourceAnalysisDuplicateForwardTypes.
Module ResourceAnalysisDuplicateForward.
Import CommonCodes Core Structural.
Import ResourceAnalysisDuplicateForwardTypes.ResourceAnalysisDuplicateForwardTypes.
Definition programs := ResourceAnalysisDuplicateForwardTypes.ResourceAnalysisDuplicateForwardTypes.programs.
Definition program_guards_from := ResourceAnalysisDuplicateForwardTypes.ResourceAnalysisDuplicateForwardTypes.program_guards_from.
Definition program_guards := ResourceAnalysisDuplicateForwardTypes.ResourceAnalysisDuplicateForwardTypes.program_guards.
Definition residual_arguments := ResourceAnalysisDuplicateForwardTypes.ResourceAnalysisDuplicateForwardTypes.residual_arguments.
Definition frame_arguments := ResourceAnalysisDuplicateForwardTypes.ResourceAnalysisDuplicateForwardTypes.frame_arguments.
Lemma generic_term_typed k : Typed ε(generic_term k)(generic_type k).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096(generic_term k)ε(generic_type k)14);
 [constructor|apply generic_type_sorted|].
 destruct k as[[]| |];time vm_compute;reflexivity.
Qed.
Definition parameter_environment := fold_left(fun e xv=>NamedTemplates.NamedTemplates.update e(fst xv)(snd xv))
 (combine(map fst parameters)parameter_values)(NamedTemplates.NamedTemplates.names []).
Lemma parameter_spine : NamedBeta.NamedBeta.NamedSpine ε parameters(NamedTemplates.NamedTemplates.names [])parameter_values parameter_environment.
Proof.
 unfold parameters,parameter_values,parameter_environment;cbn[map List.app combine fold_left fst snd].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceAnalysisNative.ResourceAnalysisNative.graph_type));[cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceAnalysisNative.ResourceAnalysisNative.graph_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceComparisonOperations.ResourceComparisonOperations.trace_type));[cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceComparisonOperations.ResourceComparisonOperations.trace_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_guard_type true));[cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_guard_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceAnalysisValidity.ResourceAnalysisValidity.guard_type false));[rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisValidity.ResourceAnalysisValidity.guard_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceComparisonGuards.ResourceComparisonGuards.guard_type));[rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceComparisonGuards.ResourceComparisonGuards.guard_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(BranchingCarrier.BranchingCarrier.gen_pair_type));[cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply BranchingCarrier.BranchingCarrier.gen_pair_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.graph_type false));[rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.graph_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.graph_type true));[rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.graph_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceDuplicateResidual.ResourceDuplicateResidual.forward_type));[cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceDuplicateResidual.ResourceDuplicateResidual.forward_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceDuplicateResidual.ResourceDuplicateResidual.head_type));[cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceDuplicateResidual.ResourceDuplicateResidual.head_typed|].
 constructor.
Qed.
Lemma parameter_type_filling k : NamedTemplates.NamedTemplates.evaluate(type_template k(NVar 90)(NVar 92))parameter_environment=Some(result_type k).
Proof.
 unfold parameter_environment,parameters,parameter_values;cbn[map List.app combine fold_left fst snd];
 rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;destruct k as[[]| |];apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Lemma parameter_term_filling k : NamedTemplates.NamedTemplates.evaluate
 (term_template k(NVar 90)(NVar 92)(NVar 93)(NVar 94)(NVar 95)(NVar 96)
  (NVar 97)(NVar 98)(NVar 99)(NVar 100))parameter_environment=Some(result k).
Proof.
 unfold parameter_environment,parameters,parameter_values;cbn[map List.app combine fold_left fst snd];
 rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;destruct k as[[]| |];apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Theorem result_typed k : Typed ε(result k)(result_type k).
Proof.
 assert(H:Typed ε(NamedBeta.NamedBeta.apply_spine(generic_term k)parameter_values)(result_type k)).
 { eapply NamedBeta.NamedBeta.named_spine_application;[exact parameter_spine|apply NamedTemplates.NamedTemplates.close_evaluate
   |apply parameter_type_filling|apply generic_term_typed]. }
 eapply subject_reduction';[exact H|constructor|].
 eapply ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.named_spine_steps;
 [exact parameter_spine|apply NamedTemplates.NamedTemplates.close_evaluate|apply parameter_term_filling].
Qed.
Definition guard_type output := result_type(endpoint_guard output).
Definition guard output := result(endpoint_guard output).
Theorem guard_type_sorted output : Typed ε(guard_type output)(𝓤 13).
Proof. apply result_type_sorted. Qed.
Theorem guard_typed output : Typed ε(guard output)(guard_type output).
Proof. apply result_typed. Qed.
Definition forward_type := result_type forward_validity.
Definition forward := result forward_validity.
Theorem forward_type_sorted : Typed ε forward_type(𝓤 13).
Proof. apply result_type_sorted. Qed.
Theorem forward_typed : Typed ε forward forward_type.
Proof. apply result_typed. Qed.
Definition head_type := result_type head_validity.
Definition head := result head_validity.
Theorem head_type_sorted : Typed ε head_type(𝓤 13).
Proof. apply result_type_sorted. Qed.
Theorem head_typed : Typed ε head head_type.
Proof. apply result_typed. Qed.
End ResourceAnalysisDuplicateForward.
Print Assumptions ResourceAnalysisDuplicateForward.guard_typed.
Print Assumptions ResourceAnalysisDuplicateForward.forward_typed.
Print Assumptions ResourceAnalysisDuplicateForward.head_typed.
