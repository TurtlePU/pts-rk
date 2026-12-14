(** Standard residual readback and low-validity evaluation, shared by the
    concrete canonicality and transport applications. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceAnalysisTripleRealizationSpine.
Import ListNotations.
Module ResourceAnalysisTripleValidityEvaluation.
Import CommonCodes Core Structural.
Definition Valid p := NamedBeta.NamedBeta.apply_spine(app InternalComparisonFolds.InternalComparisonFolds.evaluate p)[𝓤 1;Top;Bottom].
Definition Can p := app(GuardedTables.GuardedTables.can 2)(app InternalComparisonFolds.InternalComparisonFolds.evaluate p).
Definition program (output:bool) := if output then ResourceAnalysisTripleNative.ResourceAnalysisTripleNative.output_residual else ResourceAnalysisTripleNative.ResourceAnalysisTripleNative.input_residual.
Theorem program_evaluation selected n(j:Fin n)(ann u:Term nat n) A B C R d1 d2 d3
 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3 output :
 NamedTemplates.NamedTemplates.evaluate(program output)(ResourceAnalysisTripleRealizationSpine.ResourceAnalysisTripleRealizationSpine.environment selected j ann u A B C R d1 d2 d3 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3)=
 Some(ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.residual output A B C R T1 T2 T3 p1 p2 p3).
Proof.
 unfold program,ResourceAnalysisTripleRealizationSpine.ResourceAnalysisTripleRealizationSpine.environment,ResourceAnalysisTripleRealizationData.ResourceAnalysisTripleRealizationData.fields;destruct output;
 cbn[ResourceAnalysisTripleNative.ResourceAnalysisTripleNative.inputs ResourceAnalysisTripleNative.ResourceAnalysisTripleNative.inputs_from map fst combine fold_left];ResourceAnalysisTripleRealizationSpine.ResourceAnalysisTripleRealizationSpine.evaluate_result.
Qed.
Lemma valid_evaluation (e:NamedTemplates.NamedTemplates.environment 0)p v :
 NamedTemplates.NamedTemplates.evaluate p e=Some v -> NamedTemplates.NamedTemplates.evaluate(ResourceExpressionValidity.ResourceExpressionValidity.Valid p)e=Some(Valid v).
Proof.
 intro H;unfold ResourceExpressionValidity.ResourceExpressionValidity.Valid,BranchingCarrierValidity.BranchingCarrierValidity.Holds,BranchingCarrier.BranchingCarrier.Holds,ResourceExpressionValidity.ResourceExpressionValidity.Eval,Valid.
 cbn[napps fold_left NamedBeta.NamedBeta.apply_spine NamedTemplates.NamedTemplates.evaluate];rewrite H,!lift_closed_zero;reflexivity.
Qed.
Lemma can_evaluation (e:NamedTemplates.NamedTemplates.environment 0)p v :
 NamedTemplates.NamedTemplates.evaluate p e=Some v -> NamedTemplates.NamedTemplates.evaluate(BranchingCarrierValidity.BranchingCarrierValidity.Can(ResourceExpressionValidity.ResourceExpressionValidity.Eval p))e=Some(Can v).
Proof.
 intro H;unfold BranchingCarrierValidity.BranchingCarrierValidity.Can,GuardedTables.GuardedTables.Can,ResourceExpressionValidity.ResourceExpressionValidity.Eval,Can.
 cbn[NamedTemplates.NamedTemplates.evaluate];rewrite H,!lift_closed_zero;reflexivity.
Qed.
Lemma arrow_evaluation (e:NamedTemplates.NamedTemplates.environment 0)a b A B :
 NamedTemplates.NamedTemplates.evaluate a e=Some A -> NamedTemplates.NamedTemplates.evaluate b e=Some B ->
 NamedTemplates.NamedTemplates.evaluate(nArrow a b)e=Some(Arrow A B).
Proof. intros Ha Hb;cbn[nArrow NamedTemplates.NamedTemplates.evaluate];rewrite Ha,Hb;reflexivity. Qed.
End ResourceAnalysisTripleValidityEvaluation.
Print Assumptions ResourceAnalysisTripleValidityEvaluation.program_evaluation.
Print Assumptions ResourceAnalysisTripleValidityEvaluation.valid_evaluation.
Print Assumptions ResourceAnalysisTripleValidityEvaluation.can_evaluation.
Print Assumptions ResourceAnalysisTripleValidityEvaluation.arrow_evaluation.
