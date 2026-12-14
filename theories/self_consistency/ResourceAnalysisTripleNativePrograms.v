(** Closed specialization of the finite native three-occurrence assembler. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisTripleNativeAssembly ResourceAnalysisTripleNativeTypes ResourceAnalysisTripleNativeAssemblyProofs.
Import ListNotations.
Module ResourceAnalysisTripleNativePrograms.
Import CommonCodes Core Structural ResourceAnalysisTripleNative.ResourceAnalysisTripleNative
 ResourceAnalysisTripleNativeAssembly.ResourceAnalysisTripleNativeAssembly.
Definition parameter_environment := fold_left(fun e xv=>NamedTemplates.NamedTemplates.update e(fst xv)(snd xv))
 (combine(map fst parameters)parameter_values)(NamedTemplates.NamedTemplates.names []).
Lemma parameter_spine : NamedBeta.NamedBeta.NamedSpine ε parameters(NamedTemplates.NamedTemplates.names [])parameter_values parameter_environment.
Proof.
 unfold parameters,parameter_values,parameter_environment,operation_indices;
 cbn[map List.app combine fold_left fst snd Nat.add].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.graph_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceAnalysisNative.ResourceAnalysisNative.graph_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.graph_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceAnalysisNative.ResourceAnalysisNative.graph_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisLift.ResourceAnalysisLift.graph_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceAnalysisLift.ResourceAnalysisLift.graph_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonOperations.ResourceComparisonOperations.trace_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceComparisonOperations.ResourceComparisonOperations.trace_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.constructor_type ResourceAnalysisNative.ResourceAnalysisNative.variable);
 [rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisConstructors.ResourceAnalysisConstructors.constructor_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.constructor_type ResourceAnalysisNative.ResourceAnalysisNative.abstraction);
 [rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisConstructors.ResourceAnalysisConstructors.constructor_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.constructor_type ResourceAnalysisNative.ResourceAnalysisNative.application);
 [rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisConstructors.ResourceAnalysisConstructors.constructor_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.constructor_type ResourceAnalysisNative.ResourceAnalysisNative.nil);
 [rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisConstructors.ResourceAnalysisConstructors.constructor_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.constructor_type ResourceAnalysisNative.ResourceAnalysisNative.cons);
 [rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisConstructors.ResourceAnalysisConstructors.constructor_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=InternalBinary.InternalBinary.succ_output_positive_type);
 [cbn[operation_domain NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply InternalBinary.InternalBinary.succ_output_positive_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationsNative.ResourceContextOperationsNative.bound_positive_type);
 [cbn[operation_domain NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationsNative.ResourceContextOperationsNative.bound_positive_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationsNative.ResourceContextOperationsNative.outer_successor_type);
 [cbn[operation_domain NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationsNative.ResourceContextOperationsNative.outer_successor_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationsNative.ResourceContextOperationsNative.append_cons_type);
 [cbn[operation_domain NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationsNative.ResourceContextOperationsNative.append_cons_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationsNative.ResourceContextOperationsNative.bound_zero_type);
 [cbn[operation_domain NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationsNative.ResourceContextOperationsNative.bound_zero_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationsNative.ResourceContextOperationsNative.outer_zero_type);
 [cbn[operation_domain NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationsNative.ResourceContextOperationsNative.outer_zero_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationsNative.ResourceContextOperationsNative.append_nil_type);
 [cbn[operation_domain NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationsNative.ResourceContextOperationsNative.append_nil_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationsNative.ResourceContextOperationsNative.context_cons_type);
 [cbn[operation_domain NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationsNative.ResourceContextOperationsNative.context_cons_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationLaws.ResourceContextOperationLaws.append_right_unit_type);
 [cbn[operation_domain NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationLaws.ResourceContextOperationLaws.append_right_unit_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationLaws.ResourceContextOperationLaws.append_left_context_type);
 [cbn[operation_domain NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationLaws.ResourceContextOperationLaws.append_left_context_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationLaws.ResourceContextOperationLaws.append_right_context_type);
 [cbn[operation_domain NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationLaws.ResourceContextOperationLaws.append_right_context_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationLaws.ResourceContextOperationLaws.append_result_context_type);
 [cbn[operation_domain NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationLaws.ResourceContextOperationLaws.append_result_context_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=BranchingCarrier.BranchingCarrier.gen_pair_type);
 [cbn[operation_domain NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply BranchingCarrier.BranchingCarrier.gen_pair_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation_type);
 [rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.comparison_trace_type);
 [rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.comparison_trace_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint_type false false);
 [rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint_type true false);
 [rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisLiftGenerationCore.ResourceAnalysisLiftGenerationCore.generation_type false false);
 [rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisLiftGeneration.ResourceAnalysisLiftGeneration.generation_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisLiftGenerationCore.ResourceAnalysisLiftGenerationCore.generation_type false true);
 [rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisLiftGeneration.ResourceAnalysisLiftGeneration.generation_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonArrow.ResourceComparisonArrow.wrap_trace_type);
 [rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceComparisonArrow.ResourceComparisonArrow.wrap_trace_typed|].
 constructor.
Qed.
Lemma parameter_type_filling output : NamedTemplates.NamedTemplates.evaluate(type_template output(NVar 90)(NVar 92)(NVar 93)(NVar 94))
 parameter_environment=Some(graph_type output).
Proof.
 unfold parameter_environment,parameters,parameter_values,operation_indices;
 cbn[map List.app combine fold_left fst snd Nat.add];rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;
 destruct output;apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Lemma parameter_term_filling output : NamedTemplates.NamedTemplates.evaluate
 (term_template output(NVar 90)(NVar 92)(NVar 93)(NVar 94)abstract_constructors abstract_operations)
 parameter_environment=Some(graph output).
Proof.
 unfold parameter_environment,parameters,parameter_values,operation_indices;
 cbn[map List.app combine fold_left fst snd Nat.add];rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;
 destruct output;apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Theorem graph_typed output : Typed ε(graph output)(graph_type output).
Proof.
 assert(H:Typed ε(NamedBeta.NamedBeta.apply_spine(generic_term output)parameter_values)(graph_type output)).
 { eapply NamedBeta.NamedBeta.named_spine_application;[exact parameter_spine|apply NamedTemplates.NamedTemplates.close_evaluate
   |apply parameter_type_filling|apply ResourceAnalysisTripleNativeAssemblyProofs.ResourceAnalysisTripleNativeAssemblyProofs.generic_term_typed]. }
 eapply subject_reduction';[exact H|constructor|].
 eapply ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.named_spine_steps;
 [exact parameter_spine|apply NamedTemplates.NamedTemplates.close_evaluate|apply parameter_term_filling].
Qed.
End ResourceAnalysisTripleNativePrograms.
Print Assumptions ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.graph_type_sorted.
Print Assumptions ResourceAnalysisTripleNativePrograms.graph_typed.
