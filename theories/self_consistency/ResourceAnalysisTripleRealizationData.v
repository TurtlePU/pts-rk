(** Literal standard arguments and residual programs for the complete
    three-occurrence assembler. Distinct child slots are retained even when
    raw proofs coincide. Actual diagonal/comparison executions are not replaced
    by their Boolean answers. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction AbstractRewriting DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTripleContext
 ResourceAnalysisTripleBeta ResourceAnalysisLiftRealization ResourceAnalysisRealization
 ResourceComparisonDiagonalRealization ResourceComparisonArrowRealization.
Import ListNotations.
Module ResourceAnalysisTripleRealizationData.
Import CommonCodes Core Structural.
Definition fields selected {n}(j:Fin n)(ann u:Term nat n) A B C R d1 d2 d3
 G1 T1 p1 G2 T2 p2 G3 T3 p3 h1 h2 h3 :=
 [BranchingCarrier.BranchingCarrier.quote(encode_nat selected);BranchingCarrier.BranchingCarrier.quote(encode_nat(fin_number j));BranchingCarrier.BranchingCarrier.quote(encode_nat(S(fin_number j)));
 BranchingCarrier.BranchingCarrier.quote(encode_term ann);BranchingCarrier.BranchingCarrier.quote(encode_term u);BranchingCarrier.BranchingCarrier.quote(encode_term(shift u));
 BranchingCarrier.BranchingCarrier.quote A;BranchingCarrier.BranchingCarrier.quote B;BranchingCarrier.BranchingCarrier.quote C;BranchingCarrier.BranchingCarrier.quote R;BranchingCarrier.BranchingCarrier.quote d1;BranchingCarrier.BranchingCarrier.quote d2;BranchingCarrier.BranchingCarrier.quote d3;
 ResourceTripleContext.ResourceTripleContext.quote_context G1;ResourceTripleContext.ResourceTripleContext.quote_context G2;ResourceTripleContext.ResourceTripleContext.quote_context(ResourceTripleContext.ResourceTripleContext.up_context G2);ResourceTripleContext.ResourceTripleContext.quote_context G3;
 BranchingCarrier.BranchingCarrier.quote T1;BranchingCarrier.BranchingCarrier.quote T2;BranchingCarrier.BranchingCarrier.quote T3;p1;p2;p3;
 ResourceTripleContext.ResourceTripleContext.quote_context(G2++G3);ResourceTripleContext.ResourceTripleContext.quote_context(G1++G2);ResourceTripleContext.ResourceTripleContext.quote_context(G1++(G2++G3));
 BinaryRealization.BinaryRealization.natural_witness(fin_number j);
 BinaryRealization.BinaryRealization.natural_witness(S(fin_number j));
 BinaryRealization.BinaryRealization.natural_successor_witness(fin_number j);
 BranchingCarrier.BranchingCarrier.generation4(encode_term ann);BranchingCarrier.BranchingCarrier.generation4 R;h1;h2;h3;
 ResourceTripleContext.ResourceTripleContext.bound_up G2;ResourceTripleContext.ResourceTripleContext.outer_up G2;ResourceTripleContext.ResourceTripleContext.append23 G2 G3;ResourceTripleContext.ResourceTripleContext.append1_23 G1 G2 G3;
 ResourceTripleContext.ResourceTripleContext.append12 G1 G2;ResourceTripleContext.ResourceTripleContext.append12_3 G1 G2 G3;
 ResourceComparisonRealization.ResourceComparisonRealization.zip T1 A;ResourceComparisonRealization.ResourceComparisonRealization.result T1 A;ResourceComparisonRealization.ResourceComparisonRealization.witness T1 A;
 ResourceComparisonRealization.ResourceComparisonRealization.zip T2 B;ResourceComparisonRealization.ResourceComparisonRealization.result T2 B;ResourceComparisonRealization.ResourceComparisonRealization.witness T2 B;
 ResourceComparisonRealization.ResourceComparisonRealization.zip T3 C;ResourceComparisonRealization.ResourceComparisonRealization.result T3 C;ResourceComparisonRealization.ResourceComparisonRealization.witness T3 C;
 ResourceComparisonDiagonalRealization.ResourceComparisonDiagonalRealization.zip A;ResourceComparisonDiagonalRealization.ResourceComparisonDiagonalRealization.witness A;ResourceComparisonDiagonalRealization.ResourceComparisonDiagonalRealization.zip B;ResourceComparisonDiagonalRealization.ResourceComparisonDiagonalRealization.witness B;ResourceComparisonDiagonalRealization.ResourceComparisonDiagonalRealization.zip C;ResourceComparisonDiagonalRealization.ResourceComparisonDiagonalRealization.witness C].
Definition subject(output:bool){n}(j:Fin n)(ann u:Term nat n) :=
 if output then ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.contractum(var j)u else ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.redex ann(var j)u.
Definition proof_code(output:bool) A B C R d1 d2 d3 :=
 if output then ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.output_proof A B C R d1 d2 d3 else ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.input_proof A B C R d1 d2 d3.
Definition type_leaf A := ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf(app(ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker true)(BranchingCarrier.BranchingCarrier.quote A)).
Definition comparison_leaf A B := ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf(ResourceComparisonRealization.ResourceComparisonRealization.result A B).
Definition diagonal_leaf A := ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf(ResourceComparisonDiagonalRealization.ResourceComparisonDiagonalRealization.result A).
Definition wrapped_diagonal_leaf B := ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf(ResourceComparisonArrowRealization.ResourceComparisonArrowRealization.result_term(ResourceComparisonDiagonalRealization.ResourceComparisonDiagonalRealization.result B)).
Definition wrapped_comparison_leaf T B := ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf(ResourceComparisonArrowRealization.ResourceComparisonArrowRealization.result_term(ResourceComparisonRealization.ResourceComparisonRealization.result T B)).
Definition yes := ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf(GuardedTables.GuardedTables.point true).
Definition argument p b := ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both p b)yes.
Definition residual(output:bool) A B C R T1 T2 T3 p1 p2 p3 :=
 let head:=type_leaf(ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.function_type A B C R) in
 if output then ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both head(argument p1(comparison_leaf T1 A)))
 (argument p2(wrapped_comparison_leaf T2 B)))(argument p3(comparison_leaf T3 C))
 else ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both head(argument(type_leaf A)(diagonal_leaf A)))
 (argument(type_leaf B)(wrapped_diagonal_leaf B)))(argument(type_leaf C)(diagonal_leaf C)))
 (ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both p1(comparison_leaf T1 A))
 (ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both p2(comparison_leaf T2 B))(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both p3(comparison_leaf T3 C))yes))).
Definition graph_at selected {n}(j:Fin n)(ann u:Term nat n) A B C R d1 d2 d3
 G1 T1 p1 G2 T2 p2 G3 T3 p3 output :=
 ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.AnalysisAt selected(encode_term(subject output j ann u))(proof_code output A B C R d1 d2 d3)
 ((fin_number j,ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.function_type A B C R)::(G1++(G2++G3)))R(residual output A B C R T1 T2 T3 p1 p2 p3).
Definition middle_at selected n(u:Term nat n)d G T p :=
 ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.AnalysisAt selected 0(encode_term u)(encode_term(shift u))d G(ResourceTripleContext.ResourceTripleContext.up_context G)T p.
Lemma type_evaluation A : app InternalComparisonFolds.InternalComparisonFolds.evaluate(type_leaf A)=ᵝ GuardedTables.GuardedTables.point(ResourceTyping.ResourceTyping.typeb A).
Proof. apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_evaluation,ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_quote_beta. Qed.
Lemma comparison_evaluation A B : app InternalComparisonFolds.InternalComparisonFolds.evaluate(comparison_leaf A B)=ᵝ GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.code_eqb A B).
Proof. apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_evaluation,ResourceComparisonRealization.ResourceComparisonRealization.result_beta. Qed.
Lemma diagonal_evaluation A : app InternalComparisonFolds.InternalComparisonFolds.evaluate(diagonal_leaf A)=ᵝ GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.code_eqb A A).
Proof. rewrite CheckerComparisons.CheckerComparisons.code_eqb_reflexive;apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_evaluation,ResourceComparisonDiagonalRealization.ResourceComparisonDiagonalRealization.result_beta. Qed.
Lemma wrapped_beta b v : b=ᵝ GuardedTables.GuardedTables.point v -> ResourceComparisonArrowRealization.ResourceComparisonArrowRealization.result_term b=ᵝ GuardedTables.GuardedTables.point v.
Proof.
 intro H;unfold ResourceComparisonArrowRealization.ResourceComparisonArrowRealization.result_term.
 transitivity(app(app InternalCodeComparison.InternalCodeComparison.conjunction(GuardedTables.GuardedTables.point true))(app(app InternalCodeComparison.InternalCodeComparison.conjunction(GuardedTables.GuardedTables.point true))(GuardedTables.GuardedTables.point v))).
 - apply beta_app;[apply beta_app;[reflexivity|apply ResourceComparisonArrowRealization.ResourceComparisonArrowRealization.fixed_result_beta]|
 apply beta_app;[apply beta_app;[reflexivity|apply ResourceComparisonArrowRealization.ResourceComparisonArrowRealization.fixed_result_beta]|exact H]].
 - transitivity(app(app InternalCodeComparison.InternalCodeComparison.conjunction(GuardedTables.GuardedTables.point true))(GuardedTables.GuardedTables.point v));
 [apply beta_app;[reflexivity|apply InternalCodeComparison.InternalCodeComparison.conjunction_beta]|apply InternalCodeComparison.InternalCodeComparison.conjunction_beta].
Qed.
Lemma wrapped_diagonal_evaluation B : app InternalComparisonFolds.InternalComparisonFolds.evaluate(wrapped_diagonal_leaf B)=ᵝ
 GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.code_eqb(ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.empty_arrow B)(ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.empty_arrow B)).
Proof. rewrite CheckerComparisons.CheckerComparisons.code_eqb_reflexive;apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_evaluation,wrapped_beta,ResourceComparisonDiagonalRealization.ResourceComparisonDiagonalRealization.result_beta. Qed.
Lemma wrapped_comparison_evaluation T B : app InternalComparisonFolds.InternalComparisonFolds.evaluate(wrapped_comparison_leaf T B)=ᵝ
 GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.code_eqb(ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.empty_arrow T)(ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.empty_arrow B)).
Proof. rewrite ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.empty_arrow_comparison;apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_evaluation,wrapped_beta,ResourceComparisonRealization.ResourceComparisonRealization.result_beta. Qed.
Theorem residual_evaluation output A B C R T1 T2 T3 p1 p2 p3 e1 e2 e3 :
 app InternalComparisonFolds.InternalComparisonFolds.evaluate p1=ᵝ GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval e1) ->
 app InternalComparisonFolds.InternalComparisonFolds.evaluate p2=ᵝ GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval e2) ->
 app InternalComparisonFolds.InternalComparisonFolds.evaluate p3=ᵝ GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval e3) ->
 app InternalComparisonFolds.InternalComparisonFolds.evaluate(residual output A B C R T1 T2 T3 p1 p2 p3)=ᵝ
 GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval(if output then ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.target_expression A B C R T1 T2 T3 e1 e2 e3
 else ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.source_expression A B C R T1 T2 T3 e1 e2 e3)).
Proof.
 intros H1 H2 H3;destruct output;cbn[residual argument yes ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.source_expression ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.target_expression
 ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.body_expression ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.middle_reflexive ResourceTypingExpression.ResourceTypingExpression.reflexive_argument
 ResourceTypingExpression.ResourceTypingExpression.argument_expression CheckerComparisons.CheckerComparisons.eval];
 rewrite ?(proj1(ResourceTypingExpression.ResourceTypingExpression.types_expression_exact A)),
 ?(proj1(ResourceTypingExpression.ResourceTypingExpression.types_expression_exact B)),
 ?(proj1(ResourceTypingExpression.ResourceTypingExpression.types_expression_exact C)),
 ?(proj1(ResourceTypingExpression.ResourceTypingExpression.types_expression_exact(ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.function_type A B C R)));
 repeat first[apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.both_evaluation|apply type_evaluation|apply comparison_evaluation|
 apply diagonal_evaluation|apply wrapped_diagonal_evaluation|apply wrapped_comparison_evaluation|
 exact H1|exact H2|exact H3|apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_evaluation;reflexivity].
Qed.
Theorem residual_same_value A B C R T1 T2 T3 p1 p2 p3 e1 e2 e3 :
 app InternalComparisonFolds.InternalComparisonFolds.evaluate p1=ᵝ GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval e1) -> app InternalComparisonFolds.InternalComparisonFolds.evaluate p2=ᵝ GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval e2) ->
 app InternalComparisonFolds.InternalComparisonFolds.evaluate p3=ᵝ GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval e3) ->
 app InternalComparisonFolds.InternalComparisonFolds.evaluate(residual false A B C R T1 T2 T3 p1 p2 p3)=ᵝ
 app InternalComparisonFolds.InternalComparisonFolds.evaluate(residual true A B C R T1 T2 T3 p1 p2 p3).
Proof.
 intros H1 H2 H3;etransitivity;[eapply(residual_evaluation false);eassumption|].
 rewrite ResourceAnalysisTripleBeta.ResourceAnalysisTripleBeta.expression_transport;symmetry;eapply(residual_evaluation true);eassumption.
Qed.
Theorem original_beta n(j:Fin n)(ann u:Term nat n) : subject false j ann u →ᵝ subject true j ann u.
Proof. apply ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.original_beta. Qed.
Theorem source_scope n(j:Fin n)(ann u:Term nat n)output :
 Typed ε(ResourceAnalysisScope.ResourceAnalysisScope.SR.scope_witness(subject output j ann u))
 (ResourceAnalysisScope.ResourceAnalysisScope.ScopeAt n(encode_term(subject output j ann u))).
Proof. apply ResourceAnalysisScope.ResourceAnalysisScope.scope_quotation_typed. Qed.
End ResourceAnalysisTripleRealizationData.
Print Assumptions ResourceAnalysisTripleRealizationData.residual_evaluation.
Print Assumptions ResourceAnalysisTripleRealizationData.residual_same_value.
Print Assumptions ResourceAnalysisTripleRealizationData.original_beta.
Print Assumptions ResourceAnalysisTripleRealizationData.source_scope.
