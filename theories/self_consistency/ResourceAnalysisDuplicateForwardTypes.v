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
Module ResourceAnalysisDuplicateForwardTypes.
Import CommonCodes Core Structural.

Definition programs := [ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.type_leaf ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.ftype;ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.type_leaf(NVar 14);ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.type_leaf(NVar 15);
 NVar 21;ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 41);NVar 24;ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 44);ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 47);ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 50)].
Definition program_guards_from tg ag cg gp :=
 [napps tg[ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.ftype;ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.gen_f(fun _=>gp)];napps tg[NVar 14;NVar 29];napps tg[NVar 15;NVar 30];
  napps ag(map NVar[0;13;17;19;20;21;38]);napps cg(map NVar[20;14;40;41;42]);
  napps ag(map NVar[0;13;18;22;23;24;39]);napps cg(map NVar[23;15;43;44;45]);
  napps cg(map NVar[14;14;46;47;48]);napps cg(map NVar[15;15;49;50;51])].
Definition program_guards := program_guards_from(NClosed(ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_guard true))
 (NClosed(ResourceAnalysisValidity.ResourceAnalysisValidity.guard false))(NClosed ResourceComparisonGuards.ResourceComparisonGuards.guard)(NClosed BranchingCarrier.BranchingCarrier.gen_pair).
Definition residual_arguments := programs++program_guards.
Definition frame_arguments := map(fun it=>NVar(fst it))ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.inputs.
Definition endpoint_guard_from (output:bool) ag dg := napps ag
 ((NVar 0::if output then ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.target_indices else ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.source_indices)++[napps dg frame_arguments]).
Definition residual (output:bool) := if output then ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.output_residual else ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.input_residual.
Inductive conclusion_kind := endpoint_guard : bool->conclusion_kind | forward_validity | head_validity.
Definition conclusion k := match k with
 |endpoint_guard output=>BranchingCarrierValidity.BranchingCarrierValidity.Can(ResourceExpressionValidity.ResourceExpressionValidity.Eval(residual output))
 |forward_validity=>nArrow(ResourceExpressionValidity.ResourceExpressionValidity.Valid ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.input_residual)(ResourceExpressionValidity.ResourceExpressionValidity.Valid ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.output_residual)
 |head_validity=>nArrow(ResourceExpressionValidity.ResourceExpressionValidity.Valid ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.output_residual)(ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.Valid true ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.ftype)
 end.
Definition type_template k g tr := npis(ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.inputs_from g tr)(conclusion k).
Definition result_type k := close(type_template k(NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))(NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace))
 (ltac:(destruct k as[[]| |];reflexivity)).
Definition body_from k tg ag cg gp ds dt fw hd := match k with
 |endpoint_guard output=>endpoint_guard_from output ag(if output then dt else ds)
 |forward_validity=>napps fw(programs++program_guards_from tg ag cg gp)
 |head_validity=>napps hd(programs++program_guards_from tg ag cg gp)
 end.
Definition term_template k g tr tg ag cg gp ds dt fw hd := nlams(ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.inputs_from g tr)
 (body_from k tg ag cg gp ds dt fw hd).
Definition result k := close(term_template k(NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))(NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)
 (NClosed(ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_guard true))(NClosed(ResourceAnalysisValidity.ResourceAnalysisValidity.guard false))(NClosed ResourceComparisonGuards.ResourceComparisonGuards.guard)(NClosed BranchingCarrier.BranchingCarrier.gen_pair)
 (NClosed(ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.graph false))(NClosed(ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.graph true))(NClosed ResourceDuplicateResidual.ResourceDuplicateResidual.forward)(NClosed ResourceDuplicateResidual.ResourceDuplicateResidual.head))
 (ltac:(destruct k as[[]| |];reflexivity)).

Definition open_type k : Term nat 2 := match assemble(type_template k(NVar 90)(NVar 92))[90;92]with
 |Some t=>t|None=>𝓤 0 end.
Lemma open_type_sorted k : Typed ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.open_context(open_type k)(𝓤 13).
Proof. destruct k as[[]| |];RkCheck.certify_with 4096. Qed.
Lemma type_filling k : replace ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.filling(open_type k)=result_type k.
Proof.
 assert(A:NamedTemplates.NamedTemplates.evaluate(type_template k(NVar 90)(NVar 92))ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.filled_environment=Some(replace ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.filling(open_type k))).
 { rewrite(NamedTemplates.NamedTemplates.evaluate_replace _ _ _ ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.filling(NamedTemplates.NamedTemplates.names[90;92])ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.filled_environment ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.filling_environment).
   destruct k as[[]| |];reflexivity. }
 assert(B:NamedTemplates.NamedTemplates.evaluate(type_template k(NVar 90)(NVar 92))ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.filled_environment=Some(result_type k)).
 { unfold ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.filled_environment;rewrite <-!NamedTemplates.NamedTemplates.evaluate_substitute_named;destruct k as[[]| |];apply NamedTemplates.NamedTemplates.close_evaluate. }
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)(eq_trans(eq_sym A)B)).
Qed.
Theorem result_type_sorted k : Typed ε(result_type k)(𝓤 13).
Proof.
 pose proof(typing_replace _ _ _(open_type_sorted k)_ ε ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.filling ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.filling_typed)as H.
 exact(eq_rect _ (fun t=>Typed ε t(𝓤 13))H _ (type_filling k)).
Qed.

Definition parameters := [(90,NClosed ResourceAnalysisNative.ResourceAnalysisNative.graph_type);(92,NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace_type);
 (93,NClosed(ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_guard_type true));(94,ResourceAnalysisValidityTypes.ResourceAnalysisValidityTypes.type_template(NVar 90));
 (95,ResourceComparisonGuards.ResourceComparisonGuards.type_template(NVar 92));(96,NClosed BranchingCarrier.BranchingCarrier.gen_pair_type);
 (97,ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.type_template false(NVar 90)(NVar 92));(98,ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.type_template true(NVar 90)(NVar 92));
 (99,NClosed ResourceDuplicateResidual.ResourceDuplicateResidual.forward_type);(100,NClosed ResourceDuplicateResidual.ResourceDuplicateResidual.head_type)].
Definition parameter_values := [ResourceAnalysisNative.ResourceAnalysisNative.graph false;ResourceComparisonOperations.ResourceComparisonOperations.trace;ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_guard true;ResourceAnalysisValidity.ResourceAnalysisValidity.guard false;ResourceComparisonGuards.ResourceComparisonGuards.guard;
 BranchingCarrier.BranchingCarrier.gen_pair;ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.graph false;ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.graph true;ResourceDuplicateResidual.ResourceDuplicateResidual.forward;ResourceDuplicateResidual.ResourceDuplicateResidual.head].
Definition generic_type k := close(npis parameters(type_template k(NVar 90)(NVar 92)))
 (ltac:(destruct k as[[]| |];reflexivity)).
Definition generic_term k := close(nlams parameters
 (term_template k(NVar 90)(NVar 92)(NVar 93)(NVar 94)(NVar 95)(NVar 96)
  (NVar 97)(NVar 98)(NVar 99)(NVar 100)))
 (ltac:(destruct k as[[]| |];reflexivity)).
Lemma generic_type_sorted k : Typed ε(generic_type k)(𝓤 14).
Proof. destruct k as[[]| |];RkCheck.certify_with 4096. Qed.
End ResourceAnalysisDuplicateForwardTypes.
Print Assumptions ResourceAnalysisDuplicateForwardTypes.result_type_sorted.
Print Assumptions ResourceAnalysisDuplicateForwardTypes.generic_type_sorted.
