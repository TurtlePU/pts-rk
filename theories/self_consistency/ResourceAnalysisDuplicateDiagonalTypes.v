(** Independent diagonal witnesses replace generation and Boolean-answer
    fields in the exact two-occurrence frame. No truth field is added. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisDuplicateNative ResourceAnalysisDuplicateForward
 ResourceComparisonDiagonal ResourceComparisonDiagonalGeneration NamedTemplates NamedBeta SortedLambdaCheck.
Import ListNotations.
Module ResourceAnalysisDuplicateDiagonalTypes.
Import CommonCodes Core Structural.
Definition retained i := match i with 29|30|47|48|50|51=>false|_=>true end.
Definition inputs_from g tr d := filter(fun it=>retained(fst it))(ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.inputs_from g tr)++
 [(52,napps d[NVar 14;NVar 46]);(53,napps d[NVar 15;NVar 49])].
Definition inputs := inputs_from(NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))(NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)(NClosed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal).
Definition replacements gen ct i := match i with
 |29=>napps gen(map NVar[14;46;52])|30=>napps gen(map NVar[15;49;53])
 |47=>ResourceComparisonDiagonal.ResourceComparisonDiagonal.Result(NVar 14)(NVar 46)|48=>napps ct(map NVar[14;46;52])
 |50=>ResourceComparisonDiagonal.ResourceComparisonDiagonal.Result(NVar 15)(NVar 49)|51=>napps ct(map NVar[15;49;53])
 |_=>NVar i end.
Definition frame_arguments_from gen ct := map(fun it=>replacements gen ct(fst it))ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.inputs.
Definition transform_from gen ct t := fold_right(fun i e=>NamedTemplates.NamedTemplates.plug i(replacements gen ct i)e)t[29;30;47;48;50;51].
Definition adapt t := NamedTemplates.NamedTemplates.plug 47(ResourceComparisonDiagonal.ResourceComparisonDiagonal.Result(NVar 14)(NVar 46))
 (NamedTemplates.NamedTemplates.plug 50(ResourceComparisonDiagonal.ResourceComparisonDiagonal.Result(NVar 15)(NVar 49))t).
Definition input_residual := adapt ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.input_residual.
Definition output_residual := adapt ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.output_residual.
Definition source_indices := map adapt ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.source_indices.
Definition target_indices := map adapt ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.target_indices.
Inductive kind := graph_kind:bool->kind | guard_kind:bool->kind | forward_kind | head_kind.
Definition raw_conclusion k g := match k with
 |graph_kind output=>napps g(NVar 0::if output then ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.target_indices else ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.source_indices)
 |guard_kind output=>ResourceAnalysisDuplicateForwardTypes.ResourceAnalysisDuplicateForwardTypes.conclusion(ResourceAnalysisDuplicateForwardTypes.ResourceAnalysisDuplicateForwardTypes.endpoint_guard output)
 |forward_kind=>ResourceAnalysisDuplicateForwardTypes.ResourceAnalysisDuplicateForwardTypes.conclusion ResourceAnalysisDuplicateForwardTypes.ResourceAnalysisDuplicateForwardTypes.forward_validity
 |head_kind=>ResourceAnalysisDuplicateForwardTypes.ResourceAnalysisDuplicateForwardTypes.conclusion ResourceAnalysisDuplicateForwardTypes.ResourceAnalysisDuplicateForwardTypes.head_validity end.
Definition raw_type_template k g tr := npis(ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.inputs_from g tr)(raw_conclusion k g).
Definition type_template k g tr d := npis(inputs_from g tr d)(adapt(raw_conclusion k g)).
Definition result_type k := close(type_template k(NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))(NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)(NClosed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal))
 (ltac:(destruct k as[[]|[]| |];reflexivity)).
Definition comparison_type_template d tr := npis(ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_indices++[(5,napps d[NVar 0;NVar 2])])
 (napps tr[NVar 0;NVar 0;NVar 2;ResourceComparisonDiagonal.ResourceComparisonDiagonal.Result(NVar 0)(NVar 2)]).
Definition term_template g tr d gen ct f := nlams(inputs_from g tr d)(napps f(frame_arguments_from gen ct)).
Definition open_type k : Term nat 3 := match assemble(type_template k(NVar 90)(NVar 91)(NVar 92))[90;91;92]with
 |Some t=>t|None=>𝓤 0 end.
Definition open_context := ε &ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_type &lift_closed ResourceComparisonOperations.ResourceComparisonOperations.trace_type &lift_closed ResourceAnalysisNative.ResourceAnalysisNative.graph_type.
Definition filling : Fin 3->closed_term := fin_match(ResourceAnalysisNative.ResourceAnalysisNative.graph false)
 (fin_match ResourceComparisonOperations.ResourceComparisonOperations.trace(fin_match ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal(fun i:Fin 0=>match i with end))).
Local Opaque ResourceComparisonOperations.ResourceComparisonOperations.trace ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal ResourceAnalysisNative.ResourceAnalysisNative.graph.
Lemma filling_typed : TypedSub open_context ε filling.
Proof.
 intro i;dependent elimination i as[fzero|fsucc i].
 - change(Typed ε(ResourceAnalysisNative.ResourceAnalysisNative.graph false)(replace filling(lift_closed ResourceAnalysisNative.ResourceAnalysisNative.graph_type))).
   rewrite replace_lift_closed,lift_closed_zero;apply ResourceAnalysisNative.ResourceAnalysisNative.graph_sorted.
 - dependent elimination i as[fzero|fsucc i].
   + change(Typed ε ResourceComparisonOperations.ResourceComparisonOperations.trace(replace filling(lift_closed ResourceComparisonOperations.ResourceComparisonOperations.trace_type))).
     rewrite replace_lift_closed,lift_closed_zero;apply ResourceComparisonOperations.ResourceComparisonOperations.trace_sorted.
   + dependent elimination i as[fzero|fsucc i];[|dependent elimination i].
     change(Typed ε ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal(replace filling(lift_closed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_type))).
     rewrite replace_lift_closed,lift_closed_zero;apply ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_sorted.
Qed.
Lemma open_type_sorted k : Typed open_context(open_type k)(𝓤 13).
Proof. destruct k as[[]|[]| |];RkCheck.certify_with 4096. Qed.
Definition filled_environment := NamedTemplates.NamedTemplates.update(NamedTemplates.NamedTemplates.update(NamedTemplates.NamedTemplates.update(NamedTemplates.NamedTemplates.names [])
 92(lift_closed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal))91(lift_closed ResourceComparisonOperations.ResourceComparisonOperations.trace))90(lift_closed(ResourceAnalysisNative.ResourceAnalysisNative.graph false)).
Lemma filling_environment x : filled_environment x=option_map(replace filling)(NamedTemplates.NamedTemplates.names[90;91;92]x).
Proof.
 unfold filled_environment,NamedTemplates.NamedTemplates.update,NamedTemplates.NamedTemplates.names;cbn[lookup];rewrite !lift_closed_zero.
 destruct(Nat.eqb x 90),(Nat.eqb x 91),(Nat.eqb x 92);reflexivity.
Qed.
Lemma type_filling k : replace filling(open_type k)=result_type k.
Proof.
 assert(A:NamedTemplates.NamedTemplates.evaluate(type_template k(NVar 90)(NVar 91)(NVar 92))filled_environment=Some(replace filling(open_type k))).
 { rewrite(NamedTemplates.NamedTemplates.evaluate_replace _ _ _ filling(NamedTemplates.NamedTemplates.names[90;91;92])filled_environment filling_environment).
   destruct k as[[]|[]| |];reflexivity. }
 assert(B:NamedTemplates.NamedTemplates.evaluate(type_template k(NVar 90)(NVar 91)(NVar 92))filled_environment=Some(result_type k)).
 { unfold filled_environment;rewrite <-!NamedTemplates.NamedTemplates.evaluate_substitute_named;destruct k as[[]|[]| |];apply NamedTemplates.NamedTemplates.close_evaluate. }
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)(eq_trans(eq_sym A)B)).
Qed.
Theorem result_type_sorted k : Typed ε(result_type k)(𝓤 13).
Proof.
 pose proof(typing_replace _ _ _(open_type_sorted k)_ ε filling filling_typed)as H.
 exact(eq_rect _ (fun t=>Typed ε t(𝓤 13))H _ (type_filling k)).
Qed.
Definition parameters k := [(90,NClosed ResourceAnalysisNative.ResourceAnalysisNative.graph_type);(91,NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace_type);(92,NClosed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_type);
 (93,ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.type_template(NVar 92));(94,comparison_type_template(NVar 92)(NVar 91));
 (95,raw_type_template k(NVar 90)(NVar 91))].
Definition generic_type k := close(npis(parameters k)(type_template k(NVar 90)(NVar 91)(NVar 92)))
 (ltac:(destruct k as[[]|[]| |];reflexivity)).
Definition generic_term k := close(nlams(parameters k)
 (term_template(NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94)(NVar 95)))
 (ltac:(destruct k as[[]|[]| |];reflexivity)).
Lemma generic_type_sorted k : Typed ε(generic_type k)(𝓤 14).
Proof. destruct k as[[]|[]| |];RkCheck.certify_with 4096. Qed.
End ResourceAnalysisDuplicateDiagonalTypes.
Print Assumptions ResourceAnalysisDuplicateDiagonalTypes.result_type_sorted.
Print Assumptions ResourceAnalysisDuplicateDiagonalTypes.generic_type_sorted.
