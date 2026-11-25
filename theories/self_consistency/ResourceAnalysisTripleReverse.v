(** Reverse low validity for the independent three-occurrence native frame.
    All fourteen canonicality witnesses come from actual graph/type/comparison
    consumers. The generic inverse constructs the missing domain/self checks. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisTripleForward ResourceTripleInverse.
Import ListNotations.
Module ResourceAnalysisTripleReverse.
Import CommonCodes Core Structural ResourceAnalysisTripleNative.ResourceAnalysisTripleNative.
Definition arguments_from p := map NVar[15;16;17;18;39;58;59;60;61;62;63;29;30;31;50;53;56]++
 ResourceAnalysisTripleForward.ResourceAnalysisTripleForward.program_guards_from p.
Definition conclusion := nArrow(ResourceExpressionValidity.ResourceExpressionValidity.Valid output_residual)
 (ResourceExpressionValidity.ResourceExpressionValidity.Valid input_residual).
Definition type_template g l tr dg := npis(inputs_from g l tr dg)conclusion.
Definition reverse_type := close(type_template
 (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))
 (NClosed(ResourceAnalysisLift.ResourceAnalysisLift.graph false))
 (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)
 (NClosed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal))eq_refl.
Definition term_template g l tr dg p inv := nlams(inputs_from g l tr dg)(napps inv(arguments_from p)).
Definition open_type : Term nat 4 := match assemble(type_template(NVar 90)(NVar 91)(NVar 92)(NVar 93))[90;91;92;93]with Some t=>t|None=>𝓤 0 end.
Lemma open_type_sorted : Typed ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.open_context open_type(𝓤 15).
Proof. RkCheck.certify_with 4096. Qed.
Lemma type_filling : replace ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filling open_type=reverse_type.
Proof.
 assert(A:NamedTemplates.NamedTemplates.evaluate(type_template(NVar 90)(NVar 91)(NVar 92)(NVar 93))ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filled_environment=Some(replace ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filling open_type)).
 { rewrite(NamedTemplates.NamedTemplates.evaluate_replace _ _ _ ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filling(NamedTemplates.NamedTemplates.names[90;91;92;93])ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filled_environment ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filling_environment);reflexivity. }
 assert(B:NamedTemplates.NamedTemplates.evaluate(type_template(NVar 90)(NVar 91)(NVar 92)(NVar 93))ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filled_environment=Some reverse_type).
 { unfold ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filled_environment;rewrite <-!NamedTemplates.NamedTemplates.evaluate_substitute_named;apply NamedTemplates.NamedTemplates.close_evaluate. }
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)(eq_trans(eq_sym A)B)).
Qed.
Theorem reverse_type_sorted : Typed ε reverse_type(𝓤 15).
Proof.
 pose proof(typing_replace _ _ _ open_type_sorted _ ε ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filling ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filling_typed)as H.
 now rewrite type_filling in H.
Qed.
Definition parameters := ResourceAnalysisTripleForward.ResourceAnalysisTripleForward.parameters++
 [(110,ResourceTripleInverse.ResourceTripleInverse.type_template(NVar 93))].
Definition parameter_values := ResourceAnalysisTripleForward.ResourceAnalysisTripleForward.parameter_values++
 [ResourceTripleInverse.ResourceTripleInverse.inverse].
Definition generic_type := close(npis parameters(type_template(NVar 90)(NVar 91)(NVar 92)(NVar 93)))eq_refl.
Definition generic_term := close(nlams parameters(term_template(NVar 90)(NVar 91)(NVar 92)(NVar 93)NVar(NVar 110)))eq_refl.
Lemma generic_type_sorted : Typed ε generic_type(𝓤 16).
Proof. RkCheck.certify_with 4096. Qed.
Lemma generic_term_typed : Typed ε generic_term generic_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 8192 _ _ _ 16);
 [constructor|exact generic_type_sorted|]. time vm_compute;reflexivity.
Qed.
Definition parameter_environment := NamedTemplates.NamedTemplates.update
 ResourceAnalysisTripleForward.ResourceAnalysisTripleForward.parameter_environment 110
 ResourceTripleInverse.ResourceTripleInverse.inverse.
Lemma parameter_spine : NamedBeta.NamedBeta.NamedSpine ε parameters(NamedTemplates.NamedTemplates.names [])parameter_values parameter_environment.
Proof.
 unfold parameters,parameter_values,parameter_environment.
 eapply NamedBeta.NamedBeta.named_spine_append;
 [exact ResourceAnalysisTripleForward.ResourceAnalysisTripleForward.parameter_spine|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceTripleInverse.ResourceTripleInverse.inverse_type).
 - unfold ResourceAnalysisTripleForward.ResourceAnalysisTripleForward.parameter_environment,
     ResourceAnalysisTripleForward.ResourceAnalysisTripleForward.parameters,
     ResourceAnalysisTripleForward.ResourceAnalysisTripleForward.parameter_values;cbn[map combine fold_left fst snd].
   rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;
   apply NamedTemplates.NamedTemplates.close_evaluate.
 - exact ResourceTripleInverse.ResourceTripleInverse.inverse_typed.
 - constructor.
Qed.
Lemma parameter_type_filling : NamedTemplates.NamedTemplates.evaluate
 (type_template(NVar 90)(NVar 91)(NVar 92)(NVar 93))parameter_environment=Some reverse_type.
Proof.
 unfold parameter_environment,ResourceAnalysisTripleForward.ResourceAnalysisTripleForward.parameter_environment,
   ResourceAnalysisTripleForward.ResourceAnalysisTripleForward.parameters,
   ResourceAnalysisTripleForward.ResourceAnalysisTripleForward.parameter_values;cbn[map combine fold_left fst snd].
 rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;
 apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Definition reverse := NamedBeta.NamedBeta.apply_spine generic_term parameter_values.
Theorem reverse_typed : Typed ε reverse reverse_type.
Proof.
 unfold reverse;eapply NamedBeta.NamedBeta.named_spine_application
   with(body:=type_template(NVar 90)(NVar 91)(NVar 92)(NVar 93))(F:=generic_type);
 [exact parameter_spine|apply NamedTemplates.NamedTemplates.close_evaluate
 |exact parameter_type_filling|exact generic_term_typed].
Qed.
End ResourceAnalysisTripleReverse.
Print Assumptions ResourceAnalysisTripleReverse.reverse_typed.
