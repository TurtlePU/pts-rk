(** Reverse transport for the actual diagonal two-occurrence frame.
    Every canonicality guard and every missing truth conjunct is constructed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation Reduction AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisDuplicateDiagonalTypes
 ResourceComparisonDiagonalTrace ResourceDuplicateInverse SortedLambdaCheck.
Import ListNotations.
Module ResourceAnalysisDuplicateReverse.
Import CommonCodes Core Structural.
Import ResourceAnalysisDuplicateDiagonalTypes.ResourceAnalysisDuplicateDiagonalTypes.
Definition arguments_from gen ct tg ag cg gp := map NVar[14;15;16;31;46;52;49;53;21;24;41;44]++
 map(transform_from gen ct)(ResourceAnalysisDuplicateForwardTypes.ResourceAnalysisDuplicateForwardTypes.program_guards_from tg ag cg gp).
Definition conclusion := nArrow(ResourceExpressionValidity.ResourceExpressionValidity.Valid output_residual)(ResourceExpressionValidity.ResourceExpressionValidity.Valid input_residual).
Definition type_template g tr d := npis(inputs_from g tr d)conclusion.
Definition reverse_type := close(type_template(NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))(NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)(NClosed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal))eq_refl.
Definition term_template g tr d gen ct tg ag cg gp inv := nlams(inputs_from g tr d)
 (napps inv(arguments_from gen ct tg ag cg gp)).
Definition reverse := close(term_template(NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))(NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)(NClosed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal)
 (NClosed ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation)(NClosed ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.comparison_trace)
 (NClosed(ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_guard true))(NClosed(ResourceAnalysisValidity.ResourceAnalysisValidity.guard false))(NClosed ResourceComparisonGuards.ResourceComparisonGuards.guard)(NClosed BranchingCarrier.BranchingCarrier.gen_pair)
 (NClosed ResourceDuplicateInverse.ResourceDuplicateInverse.inverse))eq_refl.
Definition open_type : Term nat 3 := match assemble(type_template(NVar 90)(NVar 91)(NVar 92))[90;91;92]with
 |Some t=>t|None=>𝓤 0 end.
Lemma open_type_sorted : Typed open_context open_type(𝓤 13).
Proof. RkCheck.certify_with 4096. Qed.
Lemma type_filling : replace filling open_type=reverse_type.
Proof.
 assert(A:NamedTemplates.NamedTemplates.evaluate(type_template(NVar 90)(NVar 91)(NVar 92))filled_environment=Some(replace filling open_type)).
 { rewrite(NamedTemplates.NamedTemplates.evaluate_replace _ _ _ filling(NamedTemplates.NamedTemplates.names[90;91;92])filled_environment filling_environment);reflexivity. }
 assert(B:NamedTemplates.NamedTemplates.evaluate(type_template(NVar 90)(NVar 91)(NVar 92))filled_environment=Some reverse_type).
 { unfold filled_environment;rewrite <-!NamedTemplates.NamedTemplates.evaluate_substitute_named;apply NamedTemplates.NamedTemplates.close_evaluate. }
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)(eq_trans(eq_sym A)B)).
Qed.
Theorem reverse_type_sorted : Typed ε reverse_type(𝓤 13).
Proof.
 pose proof(typing_replace _ _ _ open_type_sorted _ ε filling filling_typed)as H.
 exact(eq_rect _ (fun t=>Typed ε t(𝓤 13))H _ type_filling).
Qed.
Definition parameters := [(90,NClosed ResourceAnalysisNative.ResourceAnalysisNative.graph_type);(91,NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace_type);(92,NClosed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_type);
 (93,ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.type_template(NVar 92));(94,comparison_type_template(NVar 92)(NVar 91));
 (95,NClosed(ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_guard_type true));(96,ResourceAnalysisValidityTypes.ResourceAnalysisValidityTypes.type_template(NVar 90));
 (97,ResourceComparisonGuards.ResourceComparisonGuards.type_template(NVar 91));(98,NClosed BranchingCarrier.BranchingCarrier.gen_pair_type);(99,ResourceDuplicateInverse.ResourceDuplicateInverse.type_template(NVar 92))].
Definition parameter_values := [ResourceAnalysisNative.ResourceAnalysisNative.graph false;ResourceComparisonOperations.ResourceComparisonOperations.trace;ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal;ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation;ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.comparison_trace;
 ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_guard true;ResourceAnalysisValidity.ResourceAnalysisValidity.guard false;ResourceComparisonGuards.ResourceComparisonGuards.guard;BranchingCarrier.BranchingCarrier.gen_pair;ResourceDuplicateInverse.ResourceDuplicateInverse.inverse].
Definition generic_type := close(npis parameters(type_template(NVar 90)(NVar 91)(NVar 92)))eq_refl.
Definition generic_term := close(nlams parameters(term_template(NVar 90)(NVar 91)(NVar 92)
 (NVar 93)(NVar 94)(NVar 95)(NVar 96)(NVar 97)(NVar 98)(NVar 99)))eq_refl.
Lemma generic_type_sorted : Typed ε generic_type(𝓤 14).
Proof. RkCheck.certify_with 4096. Qed.
Lemma generic_term_typed : Typed ε generic_term generic_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096 generic_term ε generic_type 14);
 [constructor|exact generic_type_sorted|].
 vm_compute;reflexivity.
Qed.
Definition parameter_environment := fold_left(fun e xv=>NamedTemplates.NamedTemplates.update e(fst xv)(snd xv))
 (combine(map fst parameters)parameter_values)(NamedTemplates.NamedTemplates.names []).
Lemma parameter_spine : NamedBeta.NamedBeta.NamedSpine ε parameters(NamedTemplates.NamedTemplates.names [])parameter_values parameter_environment.
Proof.
 unfold parameters,parameter_values,parameter_environment;cbn[map combine fold_left fst snd].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.graph_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceAnalysisNative.ResourceAnalysisNative.graph_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonOperations.ResourceComparisonOperations.trace_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceComparisonOperations.ResourceComparisonOperations.trace_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation_type);
 [rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.comparison_trace_type);
 [rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.comparison_trace_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_guard_type true);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_guard_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisValidity.ResourceAnalysisValidity.guard_type false);
 [rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisValidity.ResourceAnalysisValidity.guard_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonGuards.ResourceComparisonGuards.guard_type);
 [rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceComparisonGuards.ResourceComparisonGuards.guard_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=BranchingCarrier.BranchingCarrier.gen_pair_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply BranchingCarrier.BranchingCarrier.gen_pair_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceDuplicateInverse.ResourceDuplicateInverse.inverse_type);
 [rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceDuplicateInverse.ResourceDuplicateInverse.inverse_typed|].
 constructor.
Qed.
Lemma parameter_type_filling : NamedTemplates.NamedTemplates.evaluate(type_template(NVar 90)(NVar 91)(NVar 92))parameter_environment=Some reverse_type.
Proof.
 unfold parameter_environment,parameters,parameter_values;cbn[map combine fold_left fst snd].
 rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Lemma parameter_term_filling : NamedTemplates.NamedTemplates.evaluate(term_template(NVar 90)(NVar 91)(NVar 92)
 (NVar 93)(NVar 94)(NVar 95)(NVar 96)(NVar 97)(NVar 98)(NVar 99))parameter_environment=Some reverse.
Proof.
 unfold parameter_environment,parameters,parameter_values;cbn[map combine fold_left fst snd].
 rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Theorem reverse_typed : Typed ε reverse reverse_type.
Proof.
 assert(H:Typed ε(NamedBeta.NamedBeta.apply_spine generic_term parameter_values)reverse_type).
 { eapply NamedBeta.NamedBeta.named_spine_application with(body:=type_template(NVar 90)(NVar 91)(NVar 92))(F:=generic_type);
   [exact parameter_spine|apply NamedTemplates.NamedTemplates.close_evaluate|exact parameter_type_filling|exact generic_term_typed]. }
 eapply subject_reduction';[exact H|constructor|].
 eapply ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.named_spine_steps with(body:=term_template(NVar 90)(NVar 91)(NVar 92)
 (NVar 93)(NVar 94)(NVar 95)(NVar 96)(NVar 97)(NVar 98)(NVar 99));
 [exact parameter_spine|apply NamedTemplates.NamedTemplates.close_evaluate|exact parameter_term_filling].
Qed.
End ResourceAnalysisDuplicateReverse.
Print Assumptions ResourceAnalysisDuplicateReverse.reverse_typed.
