(** Concrete standard applications of the final native canonicality and
    both low-validity maps, at the same actual fourteen-slot residuals. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceAnalysisTripleRealization
 ResourceAnalysisTripleGuards ResourceAnalysisTripleForward ResourceAnalysisTripleReverse ResourceAnalysisTripleValidityEvaluation.
Import ListNotations.
Module ResourceAnalysisTripleValidityRealization.
Import CommonCodes Core Structural.
Import ResourceAnalysisTripleValidityEvaluation.ResourceAnalysisTripleValidityEvaluation.
Definition guard selected {n}(j:Fin n)(ann u:Term nat n) A B C R d1 d2 d3
 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3 output :=
 NamedBeta.NamedBeta.apply_spine(ResourceAnalysisTripleGuards.ResourceAnalysisTripleGuards.guard output)(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.fields selected j ann u A B C R d1 d2 d3 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3).
Definition transport selected {n}(j:Fin n)(ann u:Term nat n) A B C R d1 d2 d3
 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3(reverse:bool) :=
 NamedBeta.NamedBeta.apply_spine(if reverse then ResourceAnalysisTripleReverse.ResourceAnalysisTripleReverse.reverse else ResourceAnalysisTripleForward.ResourceAnalysisTripleForward.forward)
 (ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.fields selected j ann u A B C R d1 d2 d3 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3).
Theorem guard_typed selected n(j:Fin n)(ann u:Term nat n) A B C R d1 d2 d3
 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3 output :
 Typed ε p1 InternalComparisonFolds.InternalComparisonFolds.expression -> Typed ε p2 InternalComparisonFolds.InternalComparisonFolds.expression -> Typed ε p3 InternalComparisonFolds.InternalComparisonFolds.expression ->
 Typed ε h1(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.AnalysisAt selected(encode_term u)d1 G1 T1 p1) ->
 Typed ε h2(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.middle_at selected n u d2 G2 T2 p2) ->
 Typed ε h3(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.AnalysisAt selected(encode_term u)d3 G3 T3 p3) ->
 Typed ε(guard selected j ann u A B C R d1 d2 d3 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3 output)
 (Can(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.residual output A B C R T1 T2 T3 p1 p2 p3)).
Proof.
 intros H1 H2 H3 Hh1 Hh2 Hh3;unfold guard.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=ResourceAnalysisTripleNative.ResourceAnalysisTripleNative.inputs)(e:=NamedTemplates.NamedTemplates.names [])
 (final:=ResourceAnalysisTripleRealizationSpine.ResourceAnalysisTripleRealizationSpine.environment selected j ann u A B C R d1 d2 d3 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3)
 (F:=ResourceAnalysisTripleGuardCore.ResourceAnalysisTripleGuardCore.guard_type output)(body:=ResourceAnalysisTripleGuardCore.ResourceAnalysisTripleGuardCore.conclusion output).
 - apply ResourceAnalysisTripleRealizationSpine.ResourceAnalysisTripleRealizationSpine.spine_typed;assumption.
 - destruct output;apply NamedTemplates.NamedTemplates.close_evaluate.
 - apply can_evaluation;apply program_evaluation.
 - apply ResourceAnalysisTripleGuards.ResourceAnalysisTripleGuards.guard_typed.
Qed.
Theorem transport_typed selected n(j:Fin n)(ann u:Term nat n) A B C R d1 d2 d3
 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3 reverse :
 Typed ε p1 InternalComparisonFolds.InternalComparisonFolds.expression -> Typed ε p2 InternalComparisonFolds.InternalComparisonFolds.expression -> Typed ε p3 InternalComparisonFolds.InternalComparisonFolds.expression ->
 Typed ε h1(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.AnalysisAt selected(encode_term u)d1 G1 T1 p1) ->
 Typed ε h2(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.middle_at selected n u d2 G2 T2 p2) ->
 Typed ε h3(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.AnalysisAt selected(encode_term u)d3 G3 T3 p3) ->
 Typed ε(transport selected j ann u A B C R d1 d2 d3 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3 reverse)
 (Arrow(Valid(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.residual reverse A B C R T1 T2 T3 p1 p2 p3))
       (Valid(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.residual(negb reverse)A B C R T1 T2 T3 p1 p2 p3))).
Proof.
 intros H1 H2 H3 Hh1 Hh2 Hh3;unfold transport;destruct reverse.
 - eapply NamedBeta.NamedBeta.named_spine_application with(fields:=ResourceAnalysisTripleNative.ResourceAnalysisTripleNative.inputs)(e:=NamedTemplates.NamedTemplates.names [])
   (final:=ResourceAnalysisTripleRealizationSpine.ResourceAnalysisTripleRealizationSpine.environment selected j ann u A B C R d1 d2 d3 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3)
   (F:=ResourceAnalysisTripleReverse.ResourceAnalysisTripleReverse.reverse_type)(body:=ResourceAnalysisTripleReverse.ResourceAnalysisTripleReverse.conclusion).
   + apply ResourceAnalysisTripleRealizationSpine.ResourceAnalysisTripleRealizationSpine.spine_typed;assumption.
   + apply NamedTemplates.NamedTemplates.close_evaluate.
   + unfold ResourceAnalysisTripleReverse.ResourceAnalysisTripleReverse.conclusion.
     apply arrow_evaluation;apply valid_evaluation.
     * apply program_evaluation with(output:=true).
     * apply program_evaluation with(output:=false).
   + apply ResourceAnalysisTripleReverse.ResourceAnalysisTripleReverse.reverse_typed.
 - eapply NamedBeta.NamedBeta.named_spine_application with(fields:=ResourceAnalysisTripleNative.ResourceAnalysisTripleNative.inputs)(e:=NamedTemplates.NamedTemplates.names [])
   (final:=ResourceAnalysisTripleRealizationSpine.ResourceAnalysisTripleRealizationSpine.environment selected j ann u A B C R d1 d2 d3 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3)
   (F:=ResourceAnalysisTripleForward.ResourceAnalysisTripleForward.forward_type)(body:=ResourceAnalysisTripleForward.ResourceAnalysisTripleForward.conclusion false).
   + apply ResourceAnalysisTripleRealizationSpine.ResourceAnalysisTripleRealizationSpine.spine_typed;assumption.
   + apply NamedTemplates.NamedTemplates.close_evaluate.
   + unfold ResourceAnalysisTripleForward.ResourceAnalysisTripleForward.conclusion.
     apply arrow_evaluation;apply valid_evaluation.
     * apply program_evaluation with(output:=false).
     * apply program_evaluation with(output:=true).
   + apply ResourceAnalysisTripleForward.ResourceAnalysisTripleForward.forward_typed.
Qed.
Theorem standard_transport selected n(j:Fin n)(ann u:Term nat n) A B C R d1 d2 d3
 G1 T1 e1 G2 T2 e2 G3 T3 e3 :
 ResourceTypingAnalysis.ResourceTypingAnalysis.Analysis selected n u d1 G1 T1 e1 -> ResourceTypingAnalysis.ResourceTypingAnalysis.Analysis selected n u d2 G2 T2 e2 ->
 ResourceTypingAnalysis.ResourceTypingAnalysis.Analysis selected n u d3 G3 T3 e3 ->
 exists p1 p2 p3 h1 h2 h3,
 (forall output,
 Typed ε(ResourceAnalysisTripleRealization.ResourceAnalysisTripleRealization.witness selected j ann u A B C R d1 d2 d3 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3 output)
 (ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.graph_at selected j ann u A B C R d1 d2 d3 G1 T1 p1 G2 T2 p2 G3 T3 p3 output) /\
 Typed ε(guard selected j ann u A B C R d1 d2 d3 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3 output)
 (Can(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.residual output A B C R T1 T2 T3 p1 p2 p3)) /\
 app InternalComparisonFolds.InternalComparisonFolds.evaluate(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.residual output A B C R T1 T2 T3 p1 p2 p3)=ᵝ
 GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval(if output then ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.target_expression A B C R T1 T2 T3 e1 e2 e3
 else ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.source_expression A B C R T1 T2 T3 e1 e2 e3)) /\
 Typed ε(ResourceAnalysisScope.ResourceAnalysisScope.SR.scope_witness(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.subject output j ann u))
 (ResourceAnalysisScope.ResourceAnalysisScope.ScopeAt n(encode_term(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.subject output j ann u)))) /\
 (forall reverse,
 Typed ε(transport selected j ann u A B C R d1 d2 d3 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3 reverse)
 (Arrow(Valid(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.residual reverse A B C R T1 T2 T3 p1 p2 p3))
       (Valid(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.residual(negb reverse)A B C R T1 T2 T3 p1 p2 p3)))).
Proof.
 intros H1 H2 H3.
 destruct(ResourceAnalysisTripleRealization.ResourceAnalysisTripleRealization.standard_realization selected n j ann u A B C R d1 d2 d3 G1 T1 e1 G2 T2 e2 G3 T3 e3 H1 H2 H3)
 as[p1[p2[p3[h1[h2[h3[Hp1[Hp2[Hp3[Hh1[Hh2[Hh3[Hout Heq]]]]]]]]]]]]].
 exists p1,p2,p3,h1,h2,h3;split.
 - intro output;destruct(Hout output)as[Hg[He Hs]].
   split;[exact Hg|];split;[apply guard_typed;assumption|];split;assumption.
 - intro reverse;apply transport_typed;assumption.
Qed.
End ResourceAnalysisTripleValidityRealization.
Print Assumptions ResourceAnalysisTripleValidityRealization.guard_typed.
Print Assumptions ResourceAnalysisTripleValidityRealization.transport_typed.
Print Assumptions ResourceAnalysisTripleValidityRealization.standard_transport.
