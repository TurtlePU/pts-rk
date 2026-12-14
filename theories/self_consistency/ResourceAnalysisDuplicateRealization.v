(** Standard scoped realization of the finite native duplication assembler.
    Both child traces are independently supplied for the SAME original u.
    Comparisons are actual native executions, including the two self-pairs.
    Rejected residuals are retained; no validity premise is supplied. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction AbstractRewriting DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTyping ResourceTypingBeta ResourceAnalysisBeta
 BranchingCarrier BinaryRealization ResourceContextOperations ResourceContextOperationRealization
 ResourceAnalysisNative ResourceAnalysisDuplicateNative ResourceComparisonRealization
 ResourceAnalysisRealization ResourceOccurrenceRaw ResourceOccurrenceSource NamedTemplates NamedBeta.
Import ListNotations.
Module ResourceAnalysisDuplicateRealization.
Import CommonCodes Core Structural.
Definition fields selected {n}(j:Fin n)(ann u:Term nat n) A B R d1 d2 G T p D U q h k :=
 [BranchingCarrier.BranchingCarrier.quote(encode_nat selected);BranchingCarrier.BranchingCarrier.quote(encode_nat(fin_number j));BranchingCarrier.BranchingCarrier.quote(encode_nat(S(fin_number j)));
  BranchingCarrier.BranchingCarrier.quote(encode_term ann);BranchingCarrier.BranchingCarrier.quote(encode_term u);BranchingCarrier.BranchingCarrier.quote A;BranchingCarrier.BranchingCarrier.quote B;BranchingCarrier.BranchingCarrier.quote R;
  BranchingCarrier.BranchingCarrier.quote d1;BranchingCarrier.BranchingCarrier.quote d2;BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context G);BranchingCarrier.BranchingCarrier.quote T;p;
  BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context D);BranchingCarrier.BranchingCarrier.quote U;q;BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context(G++D));
  BinaryRealization.BinaryRealization.natural_witness(fin_number j);BinaryRealization.BinaryRealization.natural_witness(S(fin_number j));BinaryRealization.BinaryRealization.natural_successor_witness(fin_number j);
  BranchingCarrier.BranchingCarrier.generation4 A;BranchingCarrier.BranchingCarrier.generation4 B;BranchingCarrier.BranchingCarrier.generation4 R;BranchingCarrier.BranchingCarrier.generation4(encode_term ann);BranchingCarrier.BranchingCarrier.generation4(encode_term u);
  ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness G D;h;k;
  ResourceComparisonRealization.ResourceComparisonRealization.zip T A;ResourceComparisonRealization.ResourceComparisonRealization.result T A;ResourceComparisonRealization.ResourceComparisonRealization.witness T A;
  ResourceComparisonRealization.ResourceComparisonRealization.zip U B;ResourceComparisonRealization.ResourceComparisonRealization.result U B;ResourceComparisonRealization.ResourceComparisonRealization.witness U B;
  ResourceComparisonRealization.ResourceComparisonRealization.zip A A;ResourceComparisonRealization.ResourceComparisonRealization.result A A;ResourceComparisonRealization.ResourceComparisonRealization.witness A A;
  ResourceComparisonRealization.ResourceComparisonRealization.zip B B;ResourceComparisonRealization.ResourceComparisonRealization.result B B;ResourceComparisonRealization.ResourceComparisonRealization.witness B B].
Definition subject(output:bool) {n}(j:Fin n)(ann u:Term nat n) :=
 if output then ResourceTypingBeta.ResourceTypingBeta.dup_contractum j u else ResourceTypingBeta.ResourceTypingBeta.dup_redex j ann u.
Definition proof_code(output:bool) A B R d1 d2 :=
 if output then ResourceTypingBeta.ResourceTypingBeta.dup_output A B R d1 d2 else ResourceTypingBeta.ResourceTypingBeta.dup_input A B R d1 d2.
Definition typ_leaf A := ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf(app(ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker true)(BranchingCarrier.BranchingCarrier.quote A)).
Definition compare_leaf A B := ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf(ResourceComparisonRealization.ResourceComparisonRealization.result A B).
Definition residual(output:bool) A B R T U p q :=
 let f:=typ_leaf(ResourceTypingBeta.ResourceTypingBeta.function_type A B R) in
 let aa:=ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both(typ_leaf A)(compare_leaf A A))(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf(GuardedTables.GuardedTables.point true)) in
 let bb:=ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both(typ_leaf B)(compare_leaf B B))(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf(GuardedTables.GuardedTables.point true)) in
 let x:=ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both p(compare_leaf T A) in
 let y:=ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both q(compare_leaf U B) in
 if output then ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both f(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both x(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf(GuardedTables.GuardedTables.point true))))(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both y(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf(GuardedTables.GuardedTables.point true)))
 else ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both f aa)bb)(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both x(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both y(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf(GuardedTables.GuardedTables.point true)))).
Definition graph_at selected {n}(j:Fin n)(ann u:Term nat n)A B R d1 d2 G T p D U q output :=
 ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.AnalysisAt selected(encode_term(subject output j ann u))(proof_code output A B R d1 d2)
 ((fin_number j,ResourceTypingBeta.ResourceTypingBeta.function_type A B R)::(G++D))R(residual output A B R T U p q).
Definition witness selected {n}(j:Fin n)(ann u:Term nat n)A B R d1 d2 G T p D U q h k output :=
 NamedBeta.NamedBeta.apply_spine(ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.graph output)(fields selected j ann u A B R d1 d2 G T p D U q h k).
Ltac evaluate_result :=
 cbn[ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.inputs_from ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.graph_at_named ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.source_indices ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.target_indices ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.result_context ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.ftype ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.one ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.two ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.raw_body ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.proof_body
 ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.input_residual ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.output_residual ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.type_leaf ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.ra ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.rb ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.arg1 ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.arg2
 ResourceAnalysisNative.ResourceAnalysisNative.VariableNode ResourceAnalysisNative.ResourceAnalysisNative.Unary ResourceAnalysisNative.ResourceAnalysisNative.Binary ResourceAnalysisNative.ResourceAnalysisNative.Sort ResourceAnalysisNative.ResourceAnalysisNative.RVar ResourceAnalysisNative.ResourceAnalysisNative.RAbs ResourceAnalysisNative.ResourceAnalysisNative.RApp ResourceAnalysisNative.ResourceAnalysisNative.ArrowT ResourceAnalysisNative.ResourceAnalysisNative.Lambda ResourceAnalysisNative.ResourceAnalysisNative.Apply ResourceAnalysisNative.ResourceAnalysisNative.RC ResourceAnalysisNative.ResourceAnalysisNative.Ground
 ResourceAnalysisNative.ResourceAnalysisNative.At ResourceAnalysisNative.ResourceAnalysisNative.Atom ResourceContextOperationsNative.ResourceContextOperationsNative.Cons ResourceContextOperationsNative.ResourceContextOperationsNative.Occ ResourceContextOperationsNative.ResourceContextOperationsNative.Nil ResourceContextOperationsNative.ResourceContextOperationsNative.TypeCons ResourceExpressionValidity.ResourceExpressionValidity.Leaf ResourceExpressionValidity.ResourceExpressionValidity.Both ResourceExpressionValidity.ResourceExpressionValidity.True ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.Check BranchingCarrier.BranchingCarrier.Node
 napps fold_left graph_at subject proof_code residual typ_leaf compare_leaf ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.AnalysisAt ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.GraphAt
 ResourceTypingBeta.ResourceTypingBeta.dup_redex ResourceTypingBeta.ResourceTypingBeta.dup_contractum ResourceTypingBeta.ResourceTypingBeta.dup_body ResourceTypingBeta.ResourceTypingBeta.dup_input ResourceTypingBeta.ResourceTypingBeta.dup_output ResourceTypingBeta.ResourceTypingBeta.function_type ResourceTypingBeta.ResourceTypingBeta.one ResourceTypingBeta.ResourceTypingBeta.two
 ResourceTyping.ResourceTyping.rvar ResourceTyping.ResourceTyping.rabs ResourceTyping.ResourceTyping.rapp ResourceTyping.ResourceTyping.arrow ResourceTyping.ResourceTyping.rnil ResourceTyping.ResourceTyping.rcons encode_term fin_number ResourceContextOperations.ResourceContextOperations.encode_context ResourceContextOperations.ResourceContextOperations.cons_code ResourceContextOperations.ResourceContextOperations.nil_code
 BranchingCarrier.BranchingCarrier.quote BranchingCarrier.BranchingCarrier.PairTerm NamedBeta.NamedBeta.apply_spine ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.ZipTerm ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.TraceTerm ResourceComparisonOperations.ResourceComparisonOperations.Zip ResourceCarrierBridge.ResourceCarrierBridge.Down
 ResourceComparisonRealization.ResourceComparisonRealization.TraceTerm ResourceComparisonRealization.ResourceComparisonRealization.ZipTerm];
 repeat first[apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.evaluate_application0|apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.evaluate_closed0|reflexivity].
Ltac named_argument H := eapply NamedBeta.NamedBeta.named_spine_cons;[|exact H|];[evaluate_result|].
Ltac named_quote := eapply NamedBeta.NamedBeta.named_spine_cons;[|apply BranchingCarrier.BranchingCarrier.quote_typed|];[evaluate_result|].
Theorem witness_typed selected n(j:Fin n)(ann u:Term nat n)A B R d1 d2 G T p D U q h k output :
 Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression -> Typed ε q InternalComparisonFolds.InternalComparisonFolds.expression ->
 Typed ε h(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.AnalysisAt selected(encode_term u)d1 G T p) ->
 Typed ε k(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.AnalysisAt selected(encode_term u)d2 D U q) ->
 Typed ε(witness selected j ann u A B R d1 d2 G T p D U q h k output)
 (graph_at selected j ann u A B R d1 d2 G T p D U q output).
Proof.
 intros Hp Hq Hh Hk;unfold witness.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.inputs)(e:=fun _=>None)(F:=ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.graph_type output)
 (body:=napps(NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))(NVar 0::if output then ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.target_indices else ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.source_indices)).
 - unfold ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.inputs,ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.inputs_from,fields.
   do 12 named_quote.
   named_argument Hp.
   named_quote;named_quote.
   named_argument Hq.
   named_quote.
   named_argument (ResourceContextOperationRealization.ResourceContextOperationRealization.natural_witness_typed(fin_number j)).
   named_argument (ResourceContextOperationRealization.ResourceContextOperationRealization.natural_witness_typed(S(fin_number j))).
   named_argument (ResourceContextOperationRealization.ResourceContextOperationRealization.successor_witness_typed(fin_number j)).
   named_argument (BranchingCarrier.BranchingCarrier.generation4_typed A).
   named_argument (BranchingCarrier.BranchingCarrier.generation4_typed B).
   named_argument (BranchingCarrier.BranchingCarrier.generation4_typed R).
   named_argument (BranchingCarrier.BranchingCarrier.generation4_typed(encode_term ann)).
   named_argument (BranchingCarrier.BranchingCarrier.generation4_typed(encode_term u)).
   named_argument (ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness_typed G D).
   named_argument Hh;named_argument Hk.
   named_argument (ResourceComparisonRealization.ResourceComparisonRealization.zip_typed T A);named_argument (ResourceComparisonRealization.ResourceComparisonRealization.result_typed T A);named_argument (ResourceComparisonRealization.ResourceComparisonRealization.witness_typed T A).
   named_argument (ResourceComparisonRealization.ResourceComparisonRealization.zip_typed U B);named_argument (ResourceComparisonRealization.ResourceComparisonRealization.result_typed U B);named_argument (ResourceComparisonRealization.ResourceComparisonRealization.witness_typed U B).
   named_argument (ResourceComparisonRealization.ResourceComparisonRealization.zip_typed A A);named_argument (ResourceComparisonRealization.ResourceComparisonRealization.result_typed A A);named_argument (ResourceComparisonRealization.ResourceComparisonRealization.witness_typed A A).
   named_argument (ResourceComparisonRealization.ResourceComparisonRealization.zip_typed B B);named_argument (ResourceComparisonRealization.ResourceComparisonRealization.result_typed B B);named_argument (ResourceComparisonRealization.ResourceComparisonRealization.witness_typed B B).
   constructor.
 - destruct output;apply NamedTemplates.NamedTemplates.close_evaluate.
 - destruct output;evaluate_result.
 - apply ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.graph_typed.
Qed.
Lemma type_evaluation A : app InternalComparisonFolds.InternalComparisonFolds.evaluate(typ_leaf A) =ᵝ GuardedTables.GuardedTables.point(ResourceTyping.ResourceTyping.typeb A).
Proof. unfold typ_leaf;apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_evaluation,ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_quote_beta. Qed.
Lemma comparison_evaluation A B : app InternalComparisonFolds.InternalComparisonFolds.evaluate(compare_leaf A B) =ᵝ GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.code_eqb A B).
Proof. unfold compare_leaf;apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_evaluation,ResourceComparisonRealization.ResourceComparisonRealization.result_beta. Qed.
Theorem residual_evaluation output A B R T U p q e f :
 app InternalComparisonFolds.InternalComparisonFolds.evaluate p =ᵝ GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval e) -> app InternalComparisonFolds.InternalComparisonFolds.evaluate q =ᵝ GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval f) ->
 app InternalComparisonFolds.InternalComparisonFolds.evaluate(residual output A B R T U p q)=ᵝ
 GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval(if output then ResourceTypingExpression.ResourceTypingExpression.duplicate_target A B R T U e f else ResourceTypingExpression.ResourceTypingExpression.duplicate_source A B R T U e f)).
Proof.
 intros Hp Hq;destruct output;cbn[residual ResourceTypingExpression.ResourceTypingExpression.duplicate_target ResourceTypingExpression.ResourceTypingExpression.duplicate_source ResourceTypingExpression.ResourceTypingExpression.reflexive_argument ResourceTypingExpression.ResourceTypingExpression.argument_expression CheckerComparisons.CheckerComparisons.eval];
 rewrite ?(proj1(ResourceTypingExpression.ResourceTypingExpression.types_expression_exact A)),?(proj1(ResourceTypingExpression.ResourceTypingExpression.types_expression_exact B)),?(proj1(ResourceTypingExpression.ResourceTypingExpression.types_expression_exact(ResourceTypingBeta.ResourceTypingBeta.function_type A B R)));
 repeat first[apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.both_evaluation|apply type_evaluation|apply comparison_evaluation|exact Hp|exact Hq|
   apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_evaluation;reflexivity].
Qed.
Theorem original_beta n(j:Fin n)(ann u:Term nat n) : subject false j ann u →ᵝ subject true j ann u.
Proof. apply ResourceTypingBeta.ResourceTypingBeta.duplicate_original_beta. Qed.

Definition PairRealized selected {n}(j:Fin n)(ann u:Term nat n) A B R d1 d2 G T e D U f :=
 exists p q h k,
 Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression /\ Typed ε q InternalComparisonFolds.InternalComparisonFolds.expression /\
 Typed ε h(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.AnalysisAt selected(encode_term u)d1 G T p) /\
 Typed ε k(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.AnalysisAt selected(encode_term u)d2 D U q) /\
 (forall output,Typed ε(witness selected j ann u A B R d1 d2 G T p D U q h k output)
   (graph_at selected j ann u A B R d1 d2 G T p D U q output)) /\
 (forall output,app InternalComparisonFolds.InternalComparisonFolds.evaluate(residual output A B R T U p q) =ᵝ
   GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval(if output then ResourceTypingExpression.ResourceTypingExpression.duplicate_target A B R T U e f else ResourceTypingExpression.ResourceTypingExpression.duplicate_source A B R T U e f))).
Theorem standard_pair selected n(j:Fin n)(ann u:Term nat n) A B R d1 d2 G T e D U f :
 ResourceTypingAnalysis.ResourceTypingAnalysis.Analysis selected n u d1 G T e ->
 ResourceTypingAnalysis.ResourceTypingAnalysis.Analysis selected n u d2 D U f ->
 PairRealized selected j ann u A B R d1 d2 G T e D U f.
Proof.
 intros H1 H2.
 destruct(proj1(ResourceAnalysisRealization.ResourceAnalysisRealization.standard_analysis_realization selected)
   _ _ _ _ _ _ H1)as[p[h[Hp[Hh He]]]].
 destruct(proj1(ResourceAnalysisRealization.ResourceAnalysisRealization.standard_analysis_realization selected)
   _ _ _ _ _ _ H2)as[q[k[Hq[Hk Hf]]]].
 exists p,q,h,k;split;[exact Hp|];split;[exact Hq|];split;[exact Hh|];split;[exact Hk|];split.
 - intro output;now apply witness_typed.
 - intro output;now apply residual_evaluation.
Qed.
Theorem source_scope n(j:Fin n)(ann u:Term nat n) output :
 Typed ε(ScopeRealization.ScopeRealization.scope_witness(subject output j ann u))
 (ResourceAnalysisScope.ResourceAnalysisScope.ScopeAt n(encode_term(subject output j ann u))).
Proof. apply ResourceAnalysisScope.ResourceAnalysisScope.scope_quotation_typed. Qed.
End ResourceAnalysisDuplicateRealization.
Print Assumptions ResourceAnalysisDuplicateRealization.standard_pair.
Print Assumptions ResourceAnalysisDuplicateRealization.source_scope.

Print Assumptions ResourceAnalysisDuplicateRealization.witness_typed.
Print Assumptions ResourceAnalysisDuplicateRealization.residual_evaluation.
Print Assumptions ResourceAnalysisDuplicateRealization.original_beta.
