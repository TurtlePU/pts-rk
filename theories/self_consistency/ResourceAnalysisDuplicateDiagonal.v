(** Final diagonal frame: all removed generation/comparison fields are
    constructed by the actual independent diagonal consumers. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisDuplicateDiagonalTypes ResourceComparisonDiagonalTrace.
Import ListNotations.
Module ResourceAnalysisDuplicateDiagonal.
Import CommonCodes Core Structural.
Import ResourceAnalysisDuplicateDiagonalTypes.ResourceAnalysisDuplicateDiagonalTypes.
Definition inputs_from := ResourceAnalysisDuplicateDiagonalTypes.ResourceAnalysisDuplicateDiagonalTypes.inputs_from.
Definition inputs := ResourceAnalysisDuplicateDiagonalTypes.ResourceAnalysisDuplicateDiagonalTypes.inputs.
Definition frame_arguments := frame_arguments_from(NClosed ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation)(NClosed ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.comparison_trace).
Definition input_arguments := map(fun it=>NVar(fst it))inputs.
Definition transform := transform_from(NClosed ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation)(NClosed ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.comparison_trace).
Definition adapt := ResourceAnalysisDuplicateDiagonalTypes.ResourceAnalysisDuplicateDiagonalTypes.adapt.
Definition input_residual := ResourceAnalysisDuplicateDiagonalTypes.ResourceAnalysisDuplicateDiagonalTypes.input_residual.
Definition output_residual := ResourceAnalysisDuplicateDiagonalTypes.ResourceAnalysisDuplicateDiagonalTypes.output_residual.
Definition source_indices := ResourceAnalysisDuplicateDiagonalTypes.ResourceAnalysisDuplicateDiagonalTypes.source_indices.
Definition target_indices := ResourceAnalysisDuplicateDiagonalTypes.ResourceAnalysisDuplicateDiagonalTypes.target_indices.
Definition programs := map transform ResourceAnalysisDuplicateForward.ResourceAnalysisDuplicateForward.programs.
Definition program_guards := map transform ResourceAnalysisDuplicateForward.ResourceAnalysisDuplicateForward.program_guards.
Definition residual_arguments := programs++program_guards.
Definition raw_program k := match k with graph_kind o=>ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.graph o|guard_kind o=>ResourceAnalysisDuplicateForward.ResourceAnalysisDuplicateForward.guard o
 |forward_kind=>ResourceAnalysisDuplicateForward.ResourceAnalysisDuplicateForward.forward|head_kind=>ResourceAnalysisDuplicateForward.ResourceAnalysisDuplicateForward.head end.
Definition raw_type k := match k with graph_kind o=>ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.graph_type o|guard_kind o=>ResourceAnalysisDuplicateForward.ResourceAnalysisDuplicateForward.guard_type o
 |forward_kind=>ResourceAnalysisDuplicateForward.ResourceAnalysisDuplicateForward.forward_type|head_kind=>ResourceAnalysisDuplicateForward.ResourceAnalysisDuplicateForward.head_type end.
Lemma raw_program_typed k : Typed ε(raw_program k)(raw_type k).
Proof. destruct k;cbn[raw_program raw_type];[apply ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.graph_typed|apply ResourceAnalysisDuplicateForward.ResourceAnalysisDuplicateForward.guard_typed|apply ResourceAnalysisDuplicateForward.ResourceAnalysisDuplicateForward.forward_typed|apply ResourceAnalysisDuplicateForward.ResourceAnalysisDuplicateForward.head_typed]. Qed.
Definition result k := close(term_template(NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))(NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)(NClosed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal)
 (NClosed ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation)(NClosed ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.comparison_trace)(NClosed(raw_program k)))
 (ltac:(destruct k as[[]|[]| |];reflexivity)).
Lemma generic_term_typed k : Typed ε(generic_term k)(generic_type k).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096(generic_term k)ε(generic_type k)14);
 [constructor|apply generic_type_sorted|].
 destruct k as[[]|[]| |];time vm_compute;reflexivity.
Qed.
Definition parameter_values k := [ResourceAnalysisNative.ResourceAnalysisNative.graph false;ResourceComparisonOperations.ResourceComparisonOperations.trace;ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal;ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation;ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.comparison_trace;raw_program k].
Definition parameter_environment k := fold_left(fun e xv=>NamedTemplates.NamedTemplates.update e(fst xv)(snd xv))
 (combine(map fst(parameters k))(parameter_values k))(NamedTemplates.NamedTemplates.names []).
Lemma parameter_spine k : NamedBeta.NamedBeta.NamedSpine ε(parameters k)(NamedTemplates.NamedTemplates.names [])(parameter_values k)(parameter_environment k).
Proof.
 unfold parameters,parameter_values,parameter_environment;cbn[map List.app combine fold_left fst snd].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.graph_type);[cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceAnalysisNative.ResourceAnalysisNative.graph_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonOperations.ResourceComparisonOperations.trace_type);[cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceComparisonOperations.ResourceComparisonOperations.trace_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_type);[cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation_type);[rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.comparison_trace_type);[rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.comparison_trace_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=raw_type k);[rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;destruct k as[[]|[]| |];apply NamedTemplates.NamedTemplates.close_evaluate|apply raw_program_typed|].
 constructor.
Qed.
Lemma parameter_type_filling k : NamedTemplates.NamedTemplates.evaluate(type_template k(NVar 90)(NVar 91)(NVar 92))(parameter_environment k)=Some(result_type k).
Proof.
 unfold parameter_environment,parameters,parameter_values;cbn[map List.app combine fold_left fst snd];
 rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;destruct k as[[]|[]| |];apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Lemma parameter_term_filling k : NamedTemplates.NamedTemplates.evaluate
 (term_template(NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94)(NVar 95))(parameter_environment k)=Some(result k).
Proof.
 unfold parameter_environment,parameters,parameter_values;cbn[map List.app combine fold_left fst snd];
 rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;destruct k as[[]|[]| |];apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Theorem result_typed k : Typed ε(result k)(result_type k).
Proof.
 assert(H:Typed ε(NamedBeta.NamedBeta.apply_spine(generic_term k)(parameter_values k))(result_type k)).
 { eapply NamedBeta.NamedBeta.named_spine_application;[exact(parameter_spine k)|apply NamedTemplates.NamedTemplates.close_evaluate
   |apply parameter_type_filling|apply generic_term_typed]. }
 eapply subject_reduction';[exact H|constructor|].
 eapply ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.named_spine_steps;
 [exact(parameter_spine k)|apply NamedTemplates.NamedTemplates.close_evaluate|apply parameter_term_filling].
Qed.
Definition graph_type output := result_type(graph_kind output).
Definition graph output := result(graph_kind output).
Theorem graph_type_sorted output : Typed ε(graph_type output)(𝓤 13).
Proof. apply result_type_sorted. Qed.
Theorem graph_typed output : Typed ε(graph output)(graph_type output).
Proof. apply result_typed. Qed.
Definition guard_type output := result_type(guard_kind output).
Definition guard output := result(guard_kind output).
Theorem guard_type_sorted output : Typed ε(guard_type output)(𝓤 13).
Proof. apply result_type_sorted. Qed.
Theorem guard_typed output : Typed ε(guard output)(guard_type output).
Proof. apply result_typed. Qed.
Definition forward_type := result_type(forward_kind).
Definition forward := result(forward_kind).
Theorem forward_type_sorted : Typed ε(forward_type)(𝓤 13).
Proof. apply result_type_sorted. Qed.
Theorem forward_typed : Typed ε(forward)(forward_type).
Proof. apply result_typed. Qed.
Definition head_type := result_type(head_kind).
Definition head := result(head_kind).
Theorem head_type_sorted : Typed ε(head_type)(𝓤 13).
Proof. apply result_type_sorted. Qed.
Theorem head_typed : Typed ε(head)(head_type).
Proof. apply result_typed. Qed.
End ResourceAnalysisDuplicateDiagonal.
Print Assumptions ResourceAnalysisDuplicateDiagonal.graph_typed.
Print Assumptions ResourceAnalysisDuplicateDiagonal.guard_typed.
Print Assumptions ResourceAnalysisDuplicateDiagonal.forward_typed.
Print Assumptions ResourceAnalysisDuplicateDiagonal.head_typed.
