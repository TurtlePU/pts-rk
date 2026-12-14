(** Canonicality reentry for the finite triple frame. This checked open
    template is instantiated with the actual endpoint constructor below. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisTripleNativeTypes
 ResourceAnalysisValidity ResourceAnalysisValidityTypes SortedLambdaCheck.
Import ListNotations.
Module ResourceAnalysisTripleGuardCore.
Import CommonCodes Core Structural ResourceAnalysisTripleNative.ResourceAnalysisTripleNative.
Definition residual(output:bool) := if output then output_residual else input_residual.
Definition conclusion output := BranchingCarrierValidity.BranchingCarrierValidity.Can
 (ResourceExpressionValidity.ResourceExpressionValidity.Eval(residual output)).
Definition guard_type_template output g lift tr diag := npis(inputs_from g lift tr diag)(conclusion output).
Definition guard_type output := close(guard_type_template output
 (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))
 (NClosed(ResourceAnalysisLift.ResourceAnalysisLift.graph false))
 (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)
 (NClosed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal))
 (ltac:(destruct output;reflexivity)).
Definition frame_arguments := map(fun it=>NVar(fst it))inputs.
Definition body(output:bool) ag assemble := napps ag
 ((NVar 0::if output then target_indices else source_indices)++[napps assemble frame_arguments]).
Definition term_template output g lift tr diag ag assemble :=
 nlams(inputs_from g lift tr diag)(body output ag assemble).
Definition parameters output :=
 [(90,NClosed ResourceAnalysisNative.ResourceAnalysisNative.graph_type);
  (91,NClosed ResourceAnalysisLift.ResourceAnalysisLift.graph_type);
  (92,NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace_type);
  (93,NClosed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_type);
  (94,ResourceAnalysisValidityTypes.ResourceAnalysisValidityTypes.type_template(NVar 90));
  (95,type_template output(NVar 90)(NVar 91)(NVar 92)(NVar 93))].
Definition generic_type output := close(npis(parameters output)
 (guard_type_template output(NVar 90)(NVar 91)(NVar 92)(NVar 93)))
 (ltac:(destruct output;reflexivity)).
Definition generic_term output := close(nlams(parameters output)
 (term_template output(NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94)(NVar 95)))
 (ltac:(destruct output;reflexivity)).
Lemma generic_type_sorted output : Typed ε(generic_type output)(𝓤 16).
Proof. destruct output;RkCheck.certify_with 4096. Qed.
Lemma generic_term_typed output : Typed ε(generic_term output)(generic_type output).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096 _ _ _ 16);
 [constructor|apply generic_type_sorted|].
 destruct output;vm_compute;reflexivity.
Qed.
End ResourceAnalysisTripleGuardCore.
Print Assumptions ResourceAnalysisTripleGuardCore.generic_type_sorted.
Print Assumptions ResourceAnalysisTripleGuardCore.generic_term_typed.
