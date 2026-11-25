(** Both source generations are outputs of the independent analysis-lifting
    traversal. In particular the shifted argument can be reused in a nil
    argument rule. Exact-rank padding is constructed, never cumulativity. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceAnalysisLiftGenerationCore SortedLambdaCheck NamedInstantiation
  NamedBeta ResourceAnalysisDuplicateNative.
Import ListNotations.
Module ResourceAnalysisLiftGeneration.
Import CommonCodes Core Structural ResourceAnalysisNative.ResourceAnalysisNative
  ResourceAnalysisLift.ResourceAnalysisLift.

Import ResourceAnalysisLiftGenerationCore.ResourceAnalysisLiftGenerationCore.
Lemma parameter_spine output : NamedBeta.NamedBeta.NamedSpine ε(parameters output)(NT.names [])
  (parameter_values output)(parameter_environment output).
Proof.
  unfold parameter_environment,parameters,parameter_values;cbn[combine map fold_left fst snd].
  eapply NamedBeta.NamedBeta.named_spine_cons with(U:=CMP.trace_type);
    [cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity|exact CMP.trace_sorted|].
  eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceSourceLiftBinary.ResourceSourceLiftBinary.num_generation_type);
    [cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceSourceLiftBinary.ResourceSourceLiftBinary.num_generation_typed|].
  eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceSourceLiftIndex.ResourceSourceLiftIndex.generation_type(if output then 2 else 1));
    [cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceSourceLiftIndex.ResourceSourceLiftIndex.generation_typed|].
  eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceSourceLift.ResourceSourceLift.generation_type output);
    [cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceSourceLift.ResourceSourceLift.generation_typed|].
  constructor.
Qed.
Lemma graph_inline arguments n(e:NT.environment n) :
  NT.evaluate(graph_template arguments(NClosed CMP.trace))e=NT.evaluate(NClosed(graph arguments))e.
Proof. destruct arguments;apply NT.evaluate_close. Qed.
Lemma plug_closed x c t : NT.plug x(NClosed c)t=NT.substitute_named x c t.
Proof. induction t;cbn[NT.plug NT.substitute_named];try rewrite IHt1;try rewrite IHt2;reflexivity. Qed.
Lemma type_hole arguments output :
  type_template(graph_template arguments(NClosed CMP.trace))output=
  NT.plug 94(graph_template arguments(NClosed CMP.trace))(type_template(NVar 94)output).
Proof. destruct arguments,output;reflexivity. Qed.
Lemma substitute_type (arguments output:bool) :
  NT.substitute_named 90 CMP.trace
    (NT.substitute_named 91 ResourceSourceLiftBinary.ResourceSourceLiftBinary.num_generation
      (NT.substitute_named 92(ResourceSourceLiftIndex.ResourceSourceLiftIndex.generation(if output then 2 else 1))
        (NT.substitute_named 93(ResourceSourceLift.ResourceSourceLift.generation output)
          (type_template(graph_template arguments(NVar 90))output))))=
  type_template(graph_template arguments(NClosed CMP.trace))output.
Proof. destruct arguments,output;reflexivity. Qed.
Lemma parameter_type_filling arguments output :
  NT.evaluate(type_template(graph_template arguments(NVar 90))output)(parameter_environment output)=
  Some(generation_type arguments output).
Proof.
  unfold parameter_environment,parameters,parameter_values;cbn[combine map fold_left fst snd].
  rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed.
  rewrite substitute_type.
  rewrite type_hole.
  rewrite(NT.plug_congruence _ 94 _ (NClosed(graph arguments))(graph_inline arguments)).
  rewrite plug_closed.
  destruct arguments,output;apply NT.close_evaluate.
Qed.
Definition generation arguments output := NamedBeta.NamedBeta.apply_spine
  (generic_term arguments output)(parameter_values output).
Theorem generation_typed arguments output : Typed ε(generation arguments output)(generation_type arguments output).
Proof.
  eapply NamedBeta.NamedBeta.named_spine_application;
    [apply parameter_spine|apply NT.close_evaluate|apply parameter_type_filling|apply generic_term_typed].
Qed.
End ResourceAnalysisLiftGeneration.
Print Assumptions ResourceAnalysisLiftGenerationCore.unit11_sorted.
Print Assumptions ResourceAnalysisLiftGenerationCore.star11_typed.
Print Assumptions ResourceAnalysisLiftGenerationCore.generation_type_sorted.
Print Assumptions ResourceAnalysisLiftGeneration.generation_typed.
