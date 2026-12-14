(** Applying the existing one-step lifting programs to concrete native inputs.
    These helpers expose actual applications, with no endpoint Analysis or
    source-generation hypothesis. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import BranchingCarrier ResourceAnalysisLiftEndpoints
  ResourceAnalysisLiftGeneration NamedTemplates NamedBeta.
Import ListNotations.
Module ResourceAnalysisLiftApplications.
Import CommonCodes Core Structural.
Definition pick (target:bool)(x y:closed_term) := if target then y else x.
Definition LiftAt (s k u v q d e a p:closed_term) := NamedBeta.NamedBeta.apply_spine
 (ResourceAnalysisLift.ResourceAnalysisLift.graph false)[s;k;u;v;q;d;e;a;p].
Definition AnalysisAt (s u q d a p:closed_term) := NamedBeta.NamedBeta.apply_spine
 (ResourceAnalysisNative.ResourceAnalysisNative.graph false)[s;u;q;d;a;p].
Definition endpoint_application target s k u v q d e a p h := NamedBeta.NamedBeta.apply_spine
 (ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint target false)
 [s;k;u;v;q;d;e;a;p;h].
Ltac take_argument H ty := 
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ty);
 [cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update napps fold_left map];
  try rewrite !lift_closed_zero;unfold LiftAt, NamedBeta.NamedBeta.apply_spine;cbn[fold_left];reflexivity|exact H|].
Theorem endpoint_application_typed target s k u v q d e a p h :
 Typed ε s BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε k BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε u BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε v BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε q BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε d BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε e BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε a BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression ->
 Typed ε h(LiftAt s k u v q d e a p) ->
 Typed ε(endpoint_application target s k u v q d e a p h)
  (AnalysisAt s(pick target u v)q(pick target d e)a p).
Proof.
 intros Hs Hk Hu Hv Hq Hd He Ha Hp Hh;unfold endpoint_application.
 eapply NamedBeta.NamedBeta.named_spine_application with
  (fields:=ResourceAnalysisLiftEndpointCore.ResourceAnalysisLiftEndpointCore.inputs false
   (NClosed(ResourceAnalysisLift.ResourceAnalysisLift.graph false)))
  (e:=fun _=>None)
  (F:=ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint_type target false)
  (body:=napps(NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))
    (NVar 0::ResourceAnalysisLiftEndpointCore.ResourceAnalysisLiftEndpointCore.endpoint_indices target false)).
 - unfold ResourceAnalysisLiftEndpointCore.ResourceAnalysisLiftEndpointCore.inputs,
     ResourceAnalysisLift.ResourceAnalysisLift.lift_indices;
   take_argument Hs BranchingCarrier.BranchingCarrier.carrier.
   take_argument Hk BranchingCarrier.BranchingCarrier.carrier.
   take_argument Hu BranchingCarrier.BranchingCarrier.carrier.
   take_argument Hv BranchingCarrier.BranchingCarrier.carrier.
   take_argument Hq BranchingCarrier.BranchingCarrier.carrier.
   take_argument Hd BranchingCarrier.BranchingCarrier.carrier.
   take_argument He BranchingCarrier.BranchingCarrier.carrier.
   take_argument Ha BranchingCarrier.BranchingCarrier.carrier.
   take_argument Hp InternalComparisonFolds.InternalComparisonFolds.expression.
   eapply NamedBeta.NamedBeta.named_spine_cons with(U:=LiftAt s k u v q d e a p).
   + cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update napps fold_left map].
     try rewrite !lift_closed_zero.
     unfold LiftAt, NamedBeta.NamedBeta.apply_spine;cbn[fold_left];reflexivity.
   + exact Hh.
   +
   constructor.
 - destruct target;apply NamedTemplates.NamedTemplates.close_evaluate.
 - destruct target;cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update
     ResourceAnalysisLiftEndpointCore.ResourceAnalysisLiftEndpointCore.endpoint_indices
     ResourceAnalysisLiftEndpointCore.ResourceAnalysisLiftEndpointCore.choose napps fold_left map];
   try rewrite !lift_closed_zero;unfold AnalysisAt, LiftAt, NamedBeta.NamedBeta.apply_spine;cbn[fold_left];reflexivity.
 - exact(ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint_typed target false).
Qed.
Definition generation_application target s k u v q d e a p h := NamedBeta.NamedBeta.apply_spine
 (ResourceAnalysisLiftGeneration.ResourceAnalysisLiftGeneration.generation false target)
 [s;k;u;v;q;d;e;a;p;h].
Theorem generation_application_typed target s k u v q d e a p h :
 Typed ε s BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε k BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε u BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε v BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε q BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε d BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε e BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε a BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression ->
 Typed ε h(LiftAt s k u v q d e a p) ->
 Typed ε(generation_application target s k u v q d e a p h)
  (app BranchingCarrier.BranchingCarrier.gen(pick target u v)).
Proof.
 intros Hs Hk Hu Hv Hq Hd He Ha Hp Hh;unfold generation_application.
 eapply NamedBeta.NamedBeta.named_spine_application with
  (fields:=ResourceAnalysisLiftGenerationCore.ResourceAnalysisLiftGenerationCore.inputs_from
   (NClosed(ResourceAnalysisLift.ResourceAnalysisLift.graph false)))
  (e:=fun _=>None)
  (F:=ResourceAnalysisLiftGenerationCore.ResourceAnalysisLiftGenerationCore.generation_type false target)
  (body:=BranchingCarrier.BranchingCarrier.G
   (ResourceAnalysisLiftGenerationCore.ResourceAnalysisLiftGenerationCore.pick target(NVar 2)(NVar 3))).
 - unfold ResourceAnalysisLiftGenerationCore.ResourceAnalysisLiftGenerationCore.inputs_from,
     ResourceAnalysisLift.ResourceAnalysisLift.lift_indices;
   take_argument Hs BranchingCarrier.BranchingCarrier.carrier.
   take_argument Hk BranchingCarrier.BranchingCarrier.carrier.
   take_argument Hu BranchingCarrier.BranchingCarrier.carrier.
   take_argument Hv BranchingCarrier.BranchingCarrier.carrier.
   take_argument Hq BranchingCarrier.BranchingCarrier.carrier.
   take_argument Hd BranchingCarrier.BranchingCarrier.carrier.
   take_argument He BranchingCarrier.BranchingCarrier.carrier.
   take_argument Ha BranchingCarrier.BranchingCarrier.carrier.
   take_argument Hp InternalComparisonFolds.InternalComparisonFolds.expression.
   eapply NamedBeta.NamedBeta.named_spine_cons with(U:=LiftAt s k u v q d e a p).
   + cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update napps fold_left map].
     try rewrite !lift_closed_zero.
     unfold LiftAt, NamedBeta.NamedBeta.apply_spine;cbn[fold_left];reflexivity.
   + exact Hh.
   +
   constructor.
 - destruct target;apply NamedTemplates.NamedTemplates.close_evaluate.
 - destruct target;cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update
     ResourceAnalysisLiftGenerationCore.ResourceAnalysisLiftGenerationCore.pick
     BranchingCarrier.BranchingCarrier.G];try rewrite !lift_closed_zero;unfold AnalysisAt, LiftAt, NamedBeta.NamedBeta.apply_spine;cbn[fold_left];reflexivity.
 - exact(ResourceAnalysisLiftGeneration.ResourceAnalysisLiftGeneration.generation_typed false target).
Qed.
End ResourceAnalysisLiftApplications.
Print Assumptions ResourceAnalysisLiftApplications.endpoint_application_typed.
Print Assumptions ResourceAnalysisLiftApplications.generation_application_typed.
