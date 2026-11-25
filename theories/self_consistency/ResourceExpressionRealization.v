(** Actual comparison-program quotation and independent expression generation.
    Source analysis and traversal production remain external. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceExpressionValidity CheckerComparisons
  CodeComparisonRealization ResourceTypingExpression ResourceResidualRealization InternalExecutionGraph.
Module ResourceExpressionRealization.
Import CommonCodes Core Structural ResourceExpressionValidity.ResourceExpressionValidity.
(** All external expressions, including rejected ones, have generation.
    Comparison PROGRAMS retain both operands and their independent traversal;
    only their generation proofs use the established comparison computation. *)
Module CC := CheckerComparisons.CheckerComparisons.
Module CR := CodeComparisonRealization.CodeComparisonRealization.
Definition quoted e := F.quote_with CR.comparison e.
Lemma quoted_typed e : Typed ε(quoted e)F.expression.
Proof. apply F.quote_with_typed,CR.comparison_typed. Qed.
Lemma gen_application e : Typed ε e F.expression -> Typed ε(app gen e)(𝓤 6).
Proof. intro H;eapply arrow_application;[apply gen_sorted|exact H]. Qed.
Lemma gen_both_application e f ge gf :
  Typed ε e F.expression -> Typed ε f F.expression ->
  Typed ε ge(app gen e) -> Typed ε gf(app gen f) ->
  Typed ε(app(app(app(app gen_both e)f)ge)gf)
    (app gen(app(app F.both e)f)).
Proof.
  intros He Hf Hge Hgf;pose proof gen_both_typed as H.
  change(Typed ε gen_both(Π F.expression(Π(lift_closed F.expression)
    (Arrow(app(lift_closed gen)(var(fsucc fzero)))
      (Arrow(app(lift_closed gen)V0)
        (app(lift_closed gen)(app(app(lift_closed F.both)(var(fsucc fzero)))V0)))))))in H.
  pose proof(tApp H He)as H1;structural_substitution_in H1.
  pose proof(tApp H1 Hf)as H2;structural_substitution_in H2.
  eapply arrow_application;[eapply arrow_application;[exact H2|exact Hge]|exact Hgf].
Qed.
Fixpoint generation e : closed_term :=
  match e with
  | CC.Truth b=>gen_leaf b
  | CC.Compare x y=>gen_leaf(CC.code_eqb x y)
  | CC.Both a b=>app(app(app(app gen_both(quoted a))(quoted b))
      (generation a))(generation b)
  end.
Theorem generation_typed e : Typed ε(generation e)(app gen(quoted e)).
Proof.
  induction e;cbn[generation quoted F.quote_with].
  - apply gen_leaf_typed.
  - eapply tConv;[apply gen_leaf_typed|apply gen_application;exact(quoted_typed(CC.Compare c c0))|].
    apply beta_app;[reflexivity|];apply beta_app;[reflexivity|].
    symmetry;apply CR.comparison_beta.
  - apply gen_both_application;auto using quoted_typed.
Qed.
Module T := ResourceTypingExpression.ResourceTypingExpression.
Module R := ResourceResidualRealization.ResourceResidualRealization.
Module EG := InternalExecutionGraph.InternalExecutionGraph.
Definition program selected n source proof := quoted(T.expression selected n source proof).
Theorem program_typed selected n source proof :
  Typed ε(program selected n source proof)F.expression.
Proof. apply quoted_typed. Qed.
Theorem program_generated selected n source proof :
  Typed ε(generation(T.expression selected n source proof))
    (app gen(program selected n source proof)).
Proof. apply generation_typed. Qed.
Theorem quoted_evaluation e : app F.evaluate(quoted e)=ᵝ GT.point(CC.eval e).
Proof. apply F.evaluate_quote_canonical,CR.comparison_beta. Qed.
Theorem program_evaluation selected n source proof :
  app F.evaluate(program selected n source proof)=ᵝ
    GT.point(ResourceTyping.ResourceTyping.valid selected n source proof).
Proof. unfold program;rewrite <-T.expression_exact;apply quoted_evaluation. Qed.

Definition duplicate_map inverse A B S T U e f :=
  R.applied inverse
    (quoted(T.type_expression A))(quoted(T.type_expression B))(quoted(T.type_expression S))
    (quoted(T.argument_expression e T A))(quoted(T.argument_expression f U B))
    (generation(T.type_expression A))(generation(T.type_expression B))(generation(T.type_expression S))
    (generation(T.argument_expression e T A))(generation(T.argument_expression f U B)).
Theorem duplicate_map_typed inverse A B S T U e f :
  Typed ε(duplicate_map inverse A B S T U e f)
    (Arrow(R.valid(quoted(if inverse then T.duplicate_target A B S T U e f
      else T.duplicate_source_reduced A B S T U e f)))
      (R.valid(quoted(if inverse then T.duplicate_source_reduced A B S T U e f
        else T.duplicate_target A B S T U e f)))).
Proof.
  unfold duplicate_map;destruct inverse;apply R.applied_typed;
    auto using quoted_typed,generation_typed.
Qed.
Lemma valid_sorted e : Typed ε(R.valid(quoted e))(𝓤 1).
Proof.
  change(Typed ε(EG.holds_at(app F.evaluate(quoted e)))(𝓤 1)).
  apply EG.holds_application;eapply arrow_application;[apply F.evaluate_typed|apply quoted_typed].
Qed.
Lemma valid_beta e f : CC.eval e=CC.eval f -> R.valid(quoted e)=ᵝ R.valid(quoted f).
Proof.
  intro H;unfold R.valid.
  apply beta_app;[|reflexivity];apply beta_app;[|reflexivity];apply beta_app;[|reflexivity].
  transitivity(GT.point(CC.eval e));[apply quoted_evaluation|].
  rewrite H;symmetry;apply quoted_evaluation.
Qed.
Theorem duplicate_original_typed inverse A B S T U e f :
  Typed ε(duplicate_map inverse A B S T U e f)
    (Arrow(R.valid(quoted(if inverse then T.duplicate_target A B S T U e f
      else T.duplicate_source A B S T U e f)))
      (R.valid(quoted(if inverse then T.duplicate_source A B S T U e f
        else T.duplicate_target A B S T U e f)))).
Proof.
  eapply tConv;[apply duplicate_map_typed| |].
  - unfold Arrow;apply(tPi(a:=1)(b:=1));[apply valid_sorted|].
    match goal with |- Typed ?G (shift ?B) _ =>
      change(Typed G(shift B)(shift(@𝓤 nat 0 1))) end.
    apply weakening,valid_sorted.
  - destruct inverse;apply arrow_beta;try reflexivity;
      apply valid_beta;symmetry;apply T.duplicate_reflexive_specialization.
Qed.
Module RB := ResourceTypingBeta.ResourceTypingBeta.
(** Exact source-indexed specialization. The two premises are candidate
    analyses of the SAME source u, including rejected analyses; neither
    premise asserts acceptance. Producing these analyses is still external. *)
Theorem duplicate_raw_typed inverse selected n(j:Fin n)(ann u:Term nat n)
  A B S d1 d2 G T e D U f :
  T.analyse selected u d1=Some(G,T,e) ->
  T.analyse selected u d2=Some(D,U,f) ->
  let input:=program selected n(StructuralCodes.encode_term(RB.dup_redex j ann u))
    (RB.dup_input A B S d1 d2) in
  let output:=program selected n(StructuralCodes.encode_term(RB.dup_contractum j u))
    (RB.dup_output A B S d1 d2) in
  Typed ε(duplicate_map inverse A B S T U e f)
    (Arrow(R.valid(if inverse then output else input))
      (R.valid(if inverse then input else output))).
Proof.
  intros H1 H2;cbn zeta;unfold program.
  rewrite(T.duplicate_source_provenance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2),
    (T.duplicate_target_provenance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2).
  destruct inverse;apply duplicate_original_typed.
Qed.
End ResourceExpressionRealization.
Print Assumptions ResourceExpressionRealization.generation_typed.
Print Assumptions ResourceExpressionRealization.program_evaluation.
Print Assumptions ResourceExpressionRealization.duplicate_original_typed.
Print Assumptions ResourceExpressionRealization.duplicate_raw_typed.
