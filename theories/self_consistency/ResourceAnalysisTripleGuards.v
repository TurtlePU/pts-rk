(** Actual endpoint canonicality consumers for the complete triple frame.
    The input frame supplies no endpoint Analysis or canonicality result. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisTripleGuardCore
 ResourceAnalysisTripleNativePrograms NamedBeta.
Import ListNotations.
Module ResourceAnalysisTripleGuards.
Import CommonCodes Core Structural ResourceAnalysisTripleGuardCore.ResourceAnalysisTripleGuardCore.
Definition values output :=
 [ResourceAnalysisNative.ResourceAnalysisNative.graph false;
  ResourceAnalysisLift.ResourceAnalysisLift.graph false;
  ResourceComparisonOperations.ResourceComparisonOperations.trace;
  ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal;
  ResourceAnalysisValidity.ResourceAnalysisValidity.guard false;
  ResourceAnalysisTripleNativeAssembly.ResourceAnalysisTripleNativeAssembly.graph output].
Definition environment output := fold_left(fun e xv=>NamedTemplates.NamedTemplates.update e(fst xv)(snd xv))
 (combine(map fst(parameters output))(values output))(NamedTemplates.NamedTemplates.names []).
Lemma parameter_spine output : NamedBeta.NamedBeta.NamedSpine ε(parameters output)
 (NamedTemplates.NamedTemplates.names [])(values output)(environment output).
Proof.
 unfold parameters,values,environment;cbn[map combine fold_left fst snd].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.graph_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceAnalysisNative.ResourceAnalysisNative.graph_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisLift.ResourceAnalysisLift.graph_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceAnalysisLift.ResourceAnalysisLift.graph_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonOperations.ResourceComparisonOperations.trace_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceComparisonOperations.ResourceComparisonOperations.trace_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisValidity.ResourceAnalysisValidity.guard_type false);
 [rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisValidity.ResourceAnalysisValidity.guard_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisTripleNative.ResourceAnalysisTripleNative.graph_type output);
 [rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;destruct output;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisTripleNativePrograms.ResourceAnalysisTripleNativePrograms.graph_typed|].
 constructor.
Qed.
Lemma type_filling output : NamedTemplates.NamedTemplates.evaluate
 (guard_type_template output(NVar 90)(NVar 91)(NVar 92)(NVar 93))
 (environment output)=Some(guard_type output).
Proof.
 unfold environment,parameters,values;cbn[map combine fold_left fst snd].
 rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;
 destruct output;apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Definition guard output := NamedBeta.NamedBeta.apply_spine(generic_term output)(values output).
Theorem guard_typed output : Typed ε(guard output)(guard_type output).
Proof.
 unfold guard;eapply NamedBeta.NamedBeta.named_spine_application
 with(body:=guard_type_template output(NVar 90)(NVar 91)(NVar 92)(NVar 93))(F:=generic_type output);
 [apply parameter_spine|destruct output;apply NamedTemplates.NamedTemplates.close_evaluate|apply type_filling|apply generic_term_typed].
Qed.

Definition open_guard_type output : Term nat 4 := match assemble
 (guard_type_template output(NVar 90)(NVar 91)(NVar 92)(NVar 93))[90;91;92;93]
 with |Some t=>t|None=>𝓤 0 end.
Lemma open_guard_type_sorted output : Typed
 ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.open_context(open_guard_type output)(𝓤 15).
Proof. destruct output;RkCheck.certify_with 4096. Qed.
Lemma open_guard_filling output : replace ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filling(open_guard_type output)=guard_type output.
Proof.
 assert(E:NamedTemplates.NamedTemplates.evaluate(guard_type_template output(NVar 90)(NVar 91)(NVar 92)(NVar 93))
   ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filled_environment=
   Some(replace ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filling(open_guard_type output))).
 { rewrite(NamedTemplates.NamedTemplates.evaluate_replace _ _ _
     ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filling(NamedTemplates.NamedTemplates.names[90;91;92;93])
     ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filled_environment
     ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filling_environment).
   destruct output;reflexivity. }
 assert(F:NamedTemplates.NamedTemplates.evaluate(guard_type_template output(NVar 90)(NVar 91)(NVar 92)(NVar 93))
   ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filled_environment=Some(guard_type output)).
 { unfold ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filled_environment;
   rewrite <-!NamedTemplates.NamedTemplates.evaluate_substitute_named;
   destruct output;apply NamedTemplates.NamedTemplates.close_evaluate. }
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)(eq_trans(eq_sym E)F)).
Qed.
Theorem guard_type_sorted output : Typed ε(guard_type output)(𝓤 15).
Proof.
 pose proof(typing_replace _ _ _(open_guard_type_sorted output)_ ε
   ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filling
   ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filling_typed)as H.
 now rewrite open_guard_filling in H.
Qed.
End ResourceAnalysisTripleGuards.
Print Assumptions ResourceAnalysisTripleGuards.guard_typed.
Print Assumptions ResourceAnalysisTripleGuards.guard_type_sorted.
