(** Complete standard application of the actual native triple assembler.
    This theorem instantiates its diagonal, lifting and context certificates;
    it does not stop at an assumed endpoint graph or parametric trace algebra. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceAnalysisTripleRealizationSpine
 ResourceAnalysisTripleNativePrograms ResourceAnalysisRealization ResourceAnalysisLiftRealization.
Import ListNotations.
Module ResourceAnalysisTripleRealization.
Import CommonCodes Core Structural.
Definition witness selected {n}(j:Fin n)(ann u:Term nat n) A B C R d1 d2 d3
 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3 output :=
 NamedBeta.NamedBeta.apply_spine(ResourceAnalysisTripleNativeAssembly.ResourceAnalysisTripleNativeAssembly.graph output)
 (ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.fields selected j ann u A B C R d1 d2 d3 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3).
Theorem witness_typed selected n(j:Fin n)(ann u:Term nat n) A B C R d1 d2 d3
 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3 output :
 Typed ε p1 InternalComparisonFolds.InternalComparisonFolds.expression -> Typed ε p2 InternalComparisonFolds.InternalComparisonFolds.expression -> Typed ε p3 InternalComparisonFolds.InternalComparisonFolds.expression ->
 Typed ε h1(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.AnalysisAt selected(encode_term u)d1 G1 T1 p1) ->
 Typed ε h2(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.middle_at selected n u d2 G2 T2 p2) ->
 Typed ε h3(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.AnalysisAt selected(encode_term u)d3 G3 T3 p3) ->
 Typed ε(witness selected j ann u A B C R d1 d2 d3 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3 output)
 (ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.graph_at selected j ann u A B C R d1 d2 d3 G1 T1 p1 G2 T2 p2 G3 T3 p3 output).
Proof.
 intros H1 H2 H3 Hh1 Hh2 Hh3;unfold witness.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=ResourceAnalysisTripleNative.ResourceAnalysisTripleNative.inputs)(e:=NamedTemplates.NamedTemplates.names [])
 (final:=ResourceAnalysisTripleRealizationSpine.ResourceAnalysisTripleRealizationSpine.environment selected j ann u A B C R d1 d2 d3 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3)
 (F:=ResourceAnalysisTripleNative.ResourceAnalysisTripleNative.graph_type output)(body:=ResourceAnalysisTripleRealizationSpine.ResourceAnalysisTripleRealizationSpine.graph_body output).
 - apply ResourceAnalysisTripleRealizationSpine.ResourceAnalysisTripleRealizationSpine.spine_typed;assumption.
 - destruct output;apply NamedTemplates.NamedTemplates.close_evaluate.
 - apply ResourceAnalysisTripleRealizationSpine.ResourceAnalysisTripleRealizationSpine.graph_evaluation.
 - apply ResourceAnalysisTripleNativePrograms.ResourceAnalysisTripleNativePrograms.graph_typed.
Qed.
(** Each original child analysis supplies a separate occurrence. The middle
    proof is the actual cutoff-zero driver; its target graph is constructed. *)
Theorem standard_realization selected n(j:Fin n)(ann u:Term nat n) A B C R d1 d2 d3
 G1 T1 e1 G2 T2 e2 G3 T3 e3 :
 ResourceTypingAnalysis.ResourceTypingAnalysis.Analysis selected n u d1 G1 T1 e1 ->
 ResourceTypingAnalysis.ResourceTypingAnalysis.Analysis selected n u d2 G2 T2 e2 ->
 ResourceTypingAnalysis.ResourceTypingAnalysis.Analysis selected n u d3 G3 T3 e3 ->
 exists p1 p2 p3 h1 h2 h3,
 Typed ε p1 InternalComparisonFolds.InternalComparisonFolds.expression /\ Typed ε p2 InternalComparisonFolds.InternalComparisonFolds.expression /\ Typed ε p3 InternalComparisonFolds.InternalComparisonFolds.expression /\
 Typed ε h1(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.AnalysisAt selected(encode_term u)d1 G1 T1 p1) /\
 Typed ε h2(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.middle_at selected n u d2 G2 T2 p2) /\
 Typed ε h3(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.AnalysisAt selected(encode_term u)d3 G3 T3 p3) /\
 (forall output,
 Typed ε(witness selected j ann u A B C R d1 d2 d3 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3 output)
 (ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.graph_at selected j ann u A B C R d1 d2 d3 G1 T1 p1 G2 T2 p2 G3 T3 p3 output) /\
 app InternalComparisonFolds.InternalComparisonFolds.evaluate(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.residual output A B C R T1 T2 T3 p1 p2 p3)=ᵝ
 GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval(if output then ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.target_expression A B C R T1 T2 T3 e1 e2 e3
 else ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.source_expression A B C R T1 T2 T3 e1 e2 e3)) /\
 Typed ε(ResourceAnalysisScope.ResourceAnalysisScope.SR.scope_witness(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.subject output j ann u))
 (ResourceAnalysisScope.ResourceAnalysisScope.ScopeAt n(encode_term(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.subject output j ann u)))) /\
 app InternalComparisonFolds.InternalComparisonFolds.evaluate(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.residual false A B C R T1 T2 T3 p1 p2 p3)=ᵝ
 app InternalComparisonFolds.InternalComparisonFolds.evaluate(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.residual true A B C R T1 T2 T3 p1 p2 p3).
Proof.
 intros H1 H2 H3.
 destruct(proj1(ResourceAnalysisRealization.ResourceAnalysisRealization.standard_analysis_realization selected) _ _ _ _ _ _ H1)as[p1[h1[Hp1[Hh1 He1]]]].
 destruct(ResourceAnalysisLiftRealization.ResourceAnalysisLiftRealization.original_analysis_realization selected 0 n u d2 G2 T2 e2 H2)as[p2[h2[Hp2[Hh2 He2]]]].
 destruct(proj1(ResourceAnalysisRealization.ResourceAnalysisRealization.standard_analysis_realization selected) _ _ _ _ _ _ H3)as[p3[h3[Hp3[Hh3 He3]]]].
 change(Typed ε h2(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.middle_at selected n u d2 G2 T2 p2))in Hh2.
 exists p1,p2,p3,h1,h2,h3.
 split;[exact Hp1|];split;[exact Hp2|];split;[exact Hp3|].
 split;[exact Hh1|];split;[exact Hh2|];split;[exact Hh3|];split.
 - intro output;split;[apply witness_typed;assumption|];split.
   + apply ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.residual_evaluation;assumption.
   + apply ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.source_scope.
 - eapply ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.residual_same_value;eassumption.
Qed.
End ResourceAnalysisTripleRealization.
Print Assumptions ResourceAnalysisTripleRealization.witness_typed.
Print Assumptions ResourceAnalysisTripleRealization.standard_realization.
