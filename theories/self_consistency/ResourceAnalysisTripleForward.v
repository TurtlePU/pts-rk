(** Native forward validity/head projection for the complete finite frame.
    Every one of the fourteen leaf guards is constructed from independent
    Analysis/Lift/Trace/Diagonal evidence. No Expr.Gen or acceptance is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisTripleNativeTypes ResourceTripleTypeValidity
 ResourceTripleResidual ResourceAnalysisValidity ResourceAnalysisValidityTypes ResourceComparisonGuards
 ResourceComparisonArrowValidity NamedBeta SortedLambdaCheck.
Import ListNotations.
Module ResourceAnalysisTripleForward.
Import CommonCodes Core Structural ResourceAnalysisTripleNative.ResourceAnalysisTripleNative.
Definition gen_a_from p := napps(p 103)(map NVar[15;58;59]).
Definition gen_b_from p := napps(p 103)(map NVar[16;60;61]).
Definition gen_c_from p := napps(p 103)(map NVar[17;62;63]).
Definition gen_f_from p := napps(p 106)(map NVar[15;16;17;18]++
 [gen_a_from p;gen_b_from p;gen_c_from p;NVar 39]).
Definition middle_from p := napps(p 105)middle_arguments.
Definition trace_a_from p := napps(p 104)(map NVar[15;58;59]).
Definition trace_b_from p := napps(p 104)(map NVar[16;60;61]).
Definition trace_c_from p := napps(p 104)(map NVar[17;62;63]).
Definition program_guards_from p :=
 [napps(p 100)[ftype;gen_f_from p];napps(p 100)[NVar 15;gen_a_from p];
  napps(p 100)[NVar 16;gen_b_from p];napps(p 100)[NVar 17;gen_c_from p];
  napps(p 101)(map NVar[0;13;19;22;26;29;40]);napps(p 102)(map NVar[26;15;49;50;51]);
  napps(p 101)(map NVar[0;13;20;23;27;30]++[middle_from p]);napps(p 102)(map NVar[27;16;52;53;54]);
  napps(p 101)(map NVar[0;13;21;25;28;31;42]);napps(p 102)(map NVar[28;17;55;56;57]);
  napps(p 102)[NVar 15;NVar 15;NVar 58;diagonal_result_a;trace_a_from p];
  napps(p 107)[NVar 16;NVar 16;NVar 60;diagonal_result_b;trace_b_from p];
  napps(p 102)[NVar 17;NVar 17;NVar 62;diagonal_result_c;trace_c_from p];
  napps(p 107)(map NVar[27;16;52;53;54])].
Definition residual_arguments_from p := programs++program_guards_from p.
Definition conclusion (head:bool) :=
 if head then nArrow(ResourceExpressionValidity.ResourceExpressionValidity.Valid output_residual)
  (ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.Valid true ftype)
 else nArrow(ResourceExpressionValidity.ResourceExpressionValidity.Valid input_residual)
  (ResourceExpressionValidity.ResourceExpressionValidity.Valid output_residual).
Definition type_template head g l tr dg := npis(inputs_from g l tr dg)(conclusion head).
Definition body_from (head:bool)p := if head then napps(p 109)(residual_arguments_from p)
 else napps(p 108)(residual_arguments_from p++
 [NLam 198(ResourceExpressionValidity.ResourceExpressionValidity.Valid
   (ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 53)))(NVar 198)]).
Definition term_template head g l tr dg p := nlams(inputs_from g l tr dg)(body_from head p).
Definition result_type head := close(type_template head
 (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))
 (NClosed(ResourceAnalysisLift.ResourceAnalysisLift.graph false))
 (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)
 (NClosed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal))
 (ltac:(destruct head;reflexivity)).
Definition open_type head : Term nat 4 := match assemble(type_template head(NVar 90)(NVar 91)(NVar 92)(NVar 93))[90;91;92;93]with Some t=>t|None=>𝓤 0 end.
Lemma open_type_sorted head : Typed ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.open_context(open_type head)(𝓤 15).
Proof. destruct head;time RkCheck.certify_with 4096. Qed.
Lemma type_filling head : replace ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filling(open_type head)=result_type head.
Proof.
 assert(A:NamedTemplates.NamedTemplates.evaluate(type_template head(NVar 90)(NVar 91)(NVar 92)(NVar 93))ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filled_environment=Some(replace ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filling(open_type head))).
 { rewrite(NamedTemplates.NamedTemplates.evaluate_replace _ _ _ ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filling(NamedTemplates.NamedTemplates.names[90;91;92;93])ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filled_environment ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filling_environment).
   destruct head;reflexivity. }
 assert(B:NamedTemplates.NamedTemplates.evaluate(type_template head(NVar 90)(NVar 91)(NVar 92)(NVar 93))ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filled_environment=Some(result_type head)).
 { unfold ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filled_environment;rewrite <-!NamedTemplates.NamedTemplates.evaluate_substitute_named;destruct head;apply NamedTemplates.NamedTemplates.close_evaluate. }
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)(eq_trans(eq_sym A)B)).
Qed.
Theorem result_type_sorted head : Typed ε(result_type head)(𝓤 15).
Proof.
 pose proof(typing_replace _ _ _(open_type_sorted head)_ ε ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filling ResourceAnalysisTripleNativeTypes.ResourceAnalysisTripleNativeTypes.filling_typed)as H.
 now rewrite type_filling in H.
Qed.
Definition parameters := [(90,NClosed ResourceAnalysisNative.ResourceAnalysisNative.graph_type);
 (91,NClosed ResourceAnalysisLift.ResourceAnalysisLift.graph_type);
 (92,NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace_type);
 (93,NClosed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_type);
 (100,NClosed(ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_guard_type true));
 (101,ResourceAnalysisValidityTypes.ResourceAnalysisValidityTypes.type_template(NVar 90));
 (102,ResourceComparisonGuards.ResourceComparisonGuards.type_template(NVar 92));
 (103,ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.type_template(NVar 93));
 (104,ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.type_template(NVar 93)(NVar 92));
 (105,ResourceAnalysisLiftEndpointCore.ResourceAnalysisLiftEndpointCore.type_template false false(NVar 90)(NVar 90)(NVar 91));
 (106,NClosed ResourceTripleTypeValidity.ResourceTripleTypeValidity.gen_head_type);
 (107,ResourceComparisonArrowValidity.ResourceComparisonArrowValidity.type_template ResourceComparisonArrowValidity.ResourceComparisonArrowValidity.canonical(NVar 92));
 (108,NClosed ResourceTripleResidual.ResourceTripleResidual.forward_type);
 (109,NClosed ResourceTripleResidual.ResourceTripleResidual.head_type)].
Definition parameter_values := [ResourceAnalysisNative.ResourceAnalysisNative.graph false;
 ResourceAnalysisLift.ResourceAnalysisLift.graph false;
 ResourceComparisonOperations.ResourceComparisonOperations.trace;
 ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal;
 ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_guard true;
 ResourceAnalysisValidity.ResourceAnalysisValidity.guard false;
 ResourceComparisonGuards.ResourceComparisonGuards.guard;
 ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation;
 ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.comparison_trace;
 ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint false false;
 ResourceTripleTypeValidity.ResourceTripleTypeValidity.gen_head;
 ResourceComparisonArrowValidity.ResourceComparisonArrowValidity.guard;
 ResourceTripleResidual.ResourceTripleResidual.forward;
 ResourceTripleResidual.ResourceTripleResidual.head].
Definition actual_primitive i := match i with
 |100=>NClosed(ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_guard true)
 |101=>NClosed(ResourceAnalysisValidity.ResourceAnalysisValidity.guard false)
 |102=>NClosed(ResourceComparisonGuards.ResourceComparisonGuards.guard)
 |103=>NClosed(ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation)
 |104=>NClosed(ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.comparison_trace)
 |105=>NClosed(ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint false false)
 |106=>NClosed(ResourceTripleTypeValidity.ResourceTripleTypeValidity.gen_head)
 |107=>NClosed(ResourceComparisonArrowValidity.ResourceComparisonArrowValidity.guard)
 |108=>NClosed(ResourceTripleResidual.ResourceTripleResidual.forward)
 |109=>NClosed(ResourceTripleResidual.ResourceTripleResidual.head)
 |_=>NSort 0 end.
Definition program_guards := program_guards_from actual_primitive.
Definition residual_arguments := programs++program_guards.
Definition frame_arguments := map(fun it=>NVar(fst it))inputs.
Definition generic_type head := close(npis parameters(type_template head(NVar 90)(NVar 91)(NVar 92)(NVar 93)))(ltac:(destruct head;reflexivity)).
Definition generic_term head := close(nlams parameters(term_template head(NVar 90)(NVar 91)(NVar 92)(NVar 93)NVar))(ltac:(destruct head;reflexivity)).
Lemma generic_type_sorted head : Typed ε(generic_type head)(𝓤 16).
Proof. destruct head;time RkCheck.certify_with 4096. Qed.
Lemma generic_term_typed head : Typed ε(generic_term head)(generic_type head).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 8192 _ _ _ 16);
 [constructor|apply generic_type_sorted|]. destruct head;time vm_compute;reflexivity.
Qed.
Definition parameter_environment := fold_left(fun e xv=>NamedTemplates.NamedTemplates.update e(fst xv)(snd xv))
 (combine(map fst parameters)parameter_values)(NamedTemplates.NamedTemplates.names []).
Lemma parameter_spine : NamedBeta.NamedBeta.NamedSpine ε parameters(NamedTemplates.NamedTemplates.names [])parameter_values parameter_environment.
Proof.
 unfold parameters,parameter_values,parameter_environment;cbn[map combine fold_left fst snd].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceAnalysisNative.ResourceAnalysisNative.graph_type));
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceAnalysisNative.ResourceAnalysisNative.graph_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceAnalysisLift.ResourceAnalysisLift.graph_type));
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceAnalysisLift.ResourceAnalysisLift.graph_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceComparisonOperations.ResourceComparisonOperations.trace_type));
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceComparisonOperations.ResourceComparisonOperations.trace_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_type));
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_guard_type true));
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_guard_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceAnalysisValidity.ResourceAnalysisValidity.guard_type false));
 [rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisValidity.ResourceAnalysisValidity.guard_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceComparisonGuards.ResourceComparisonGuards.guard_type));
 [rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceComparisonGuards.ResourceComparisonGuards.guard_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation_type));
 [rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.comparison_trace_type));
 [rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.comparison_trace_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint_type false false));
 [rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceTripleTypeValidity.ResourceTripleTypeValidity.gen_head_type));
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceTripleTypeValidity.ResourceTripleTypeValidity.gen_head_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceComparisonArrowValidity.ResourceComparisonArrowValidity.guard_type));
 [rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceComparisonArrowValidity.ResourceComparisonArrowValidity.guard_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceTripleResidual.ResourceTripleResidual.forward_type));
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceTripleResidual.ResourceTripleResidual.forward_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceTripleResidual.ResourceTripleResidual.head_type));
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceTripleResidual.ResourceTripleResidual.head_typed|].
 constructor.
Qed.
Lemma parameter_type_filling head : NamedTemplates.NamedTemplates.evaluate(type_template head(NVar 90)(NVar 91)(NVar 92)(NVar 93))parameter_environment=Some(result_type head).
Proof.
 unfold parameter_environment,parameters,parameter_values;cbn[map combine fold_left fst snd].
 rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;
 destruct head;apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Definition result head := NamedBeta.NamedBeta.apply_spine(generic_term head)parameter_values.
Theorem result_typed head : Typed ε(result head)(result_type head).
Proof.
 unfold result;eapply NamedBeta.NamedBeta.named_spine_application;
 [exact parameter_spine|destruct head;apply NamedTemplates.NamedTemplates.close_evaluate
 |apply parameter_type_filling|apply generic_term_typed].
Qed.
Definition forward_type := result_type false.
Definition forward := result false.
Theorem forward_type_sorted : Typed ε forward_type(𝓤 15).
Proof. apply result_type_sorted. Qed.
Theorem forward_typed : Typed ε forward forward_type.
Proof. apply result_typed. Qed.
Definition head_type := result_type true.
Definition head := result true.
Theorem head_type_sorted : Typed ε head_type(𝓤 15).
Proof. apply result_type_sorted. Qed.
Theorem head_typed : Typed ε head head_type.
Proof. apply result_typed. Qed.
End ResourceAnalysisTripleForward.
Print Assumptions ResourceAnalysisTripleForward.forward_typed.
Print Assumptions ResourceAnalysisTripleForward.head_typed.
