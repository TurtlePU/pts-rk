(** Every standard scoped annotated erasure has the constructed native graph
    at BOTH exact raw endpoints. The erased u and annotation are arbitrary
    original terms, with no resource derivation or acceptance assumption. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction AbstractRewriting DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTyping ResourceTypingBeta
 BranchingCarrier BinaryRealization ResourceContextOperations ResourceContextOperationRealization
 ResourceAnalysisNative ResourceAnalysisEraseNative NamedTemplates NamedBeta.
Import ListNotations.
Module ResourceAnalysisEraseRealization.
Import CommonCodes Core Structural.
Module BC := BranchingCarrier.BranchingCarrier.
Module B := ResourceTypingBeta.ResourceTypingBeta.
Module R := ResourceTyping.ResourceTyping.
Module O := ResourceContextOperations.ResourceContextOperations.
Module OR := ResourceContextOperationRealization.ResourceContextOperationRealization.
Module BR := BinaryRealization.BinaryRealization.
Module N := ResourceAnalysisNative.ResourceAnalysisNative.
Module Q := ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.
Module E := ResourceExpressionValidity.ResourceExpressionValidity.
Module T := ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.
Module F := InternalComparisonFolds.InternalComparisonFolds.
Module GT := GuardedTables.GuardedTables.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Definition fields selected {n}(j:Fin n)(ann u:Term nat n)A :=
 [BC.quote(encode_nat selected);BC.quote(encode_nat(fin_number j));BC.quote(encode_nat(S(fin_number j)));
  BC.quote A;BC.quote(encode_term ann);BC.quote(encode_term u);
  BR.natural_witness(fin_number j);BR.natural_witness(S(fin_number j));
  BR.natural_successor_witness(fin_number j);BC.generation4 A;
  BC.generation4(encode_term ann);BC.generation4(encode_term u)].
Definition subject (inverse:bool) {n}(j:Fin n)(ann u:Term nat n) :=
 if inverse then var j else B.erase_redex j ann u.
Definition proof_code (inverse:bool) A := if inverse then R.rvar A else B.erase_input A.
Definition residual (inverse:bool) A :=
 let e:=app F.leaf(app(T.checker true)(BC.quote A)) in
 if inverse then e else app(app F.both e)(app F.leaf(GT.point true)).
Definition graph_at selected {n}(j:Fin n)(ann u:Term nat n)A inverse :=
 NB.apply_spine(N.graph false)[BC.quote(encode_nat selected);
  BC.quote(encode_term(subject inverse j ann u));BC.quote(proof_code inverse A);
  BC.quote(O.encode_context[(fin_number j,A)]);BC.quote A;residual inverse A].
Definition witness selected {n}(j:Fin n)(ann u:Term nat n)A inverse :=
 NB.apply_spine(Q.graph inverse)(fields selected j ann u A).
Lemma evaluate_closed0 c(e:NT.environment 0) : NT.evaluate(NClosed c)e=Some c.
Proof. cbn[NT.evaluate];now rewrite lift_closed_zero. Qed.
Lemma evaluate_application0 f x(e:NT.environment 0)u v :
 NT.evaluate f e=Some u -> NT.evaluate x e=Some v ->
 NT.evaluate(NApp f x)e=Some(app u v).
Proof. intros Hf Hx;cbn[NT.evaluate];now rewrite Hf,Hx. Qed.
Ltac evaluate_result :=
 cbn[Q.source_indices Q.target_indices Q.result_context Q.residual
 N.VariableNode N.Unary N.Binary N.Sort N.RVar N.RAbs N.RApp N.ArrowT N.Lambda N.Apply N.RC N.Ground
 N.At N.Atom Q.O.Cons Q.O.Occ Q.O.Nil Q.O.TypeCons E.Leaf E.Both E.True
 T.Check BC.Node napps fold_left graph_at subject proof_code residual
 B.erase_redex B.erase_input R.rvar R.rabs R.rapp R.rnil R.rcons
 encode_term O.encode_context O.cons_code O.nil_code BC.quote BC.PairTerm NB.apply_spine];
 repeat first[apply evaluate_application0|apply evaluate_closed0|reflexivity].
Theorem witness_typed selected n(j:Fin n)(ann u:Term nat n)A inverse :
 Typed ε(witness selected j ann u A inverse)(graph_at selected j ann u A inverse).
Proof.
 unfold witness.
 eapply NB.named_spine_application with(fields:=Q.inputs)(e:=fun _=>None)
 (F:=Q.graph_type inverse)
 (body:=napps(NClosed(N.graph false))(NVar 0::if inverse then Q.target_indices else Q.source_indices)).
 - unfold Q.inputs,fields;repeat(eapply NB.named_spine_cons;[reflexivity|
    first[apply BC.quote_typed|apply OR.natural_witness_typed|apply OR.successor_witness_typed|apply BC.generation4_typed]|]);constructor.
 - destruct inverse;apply NT.close_evaluate.
 - destruct inverse;evaluate_result.
 - apply Q.graph_typed.
Qed.
Lemma type_residual_evaluation A :
 app F.evaluate(app F.leaf(app(T.checker true)(BC.quote A))) =ᵝ GT.point(R.typeb A).
Proof. etransitivity;[apply F.evaluate_leaf_beta|apply T.checker_quote_beta]. Qed.
Theorem residual_evaluation inverse A :
 app F.evaluate(residual inverse A) =ᵝ GT.point(R.typeb A).
Proof.
 destruct inverse;cbn[residual];[apply type_residual_evaluation|].
 etransitivity;[apply F.evaluate_both_beta|].
 transitivity(app(app F.conjunction(GT.point(R.typeb A)))(GT.point true)).
 - apply beta_app;[apply beta_app;[reflexivity|apply type_residual_evaluation]|apply F.evaluate_leaf_beta].
 - transitivity(GT.point(andb(R.typeb A)true));[apply F.conjunction_beta|rewrite Bool.andb_true_r;reflexivity].
Qed.
Theorem original_beta n(j:Fin n)(ann u:Term nat n) :
 subject false j ann u →ᵝ subject true j ann u.
Proof. apply B.erase_original_beta. Qed.
Theorem both_graphs_without_argument_analysis selected n(j:Fin n)(ann u:Term nat n)A :
 Typed ε(witness selected j ann u A false)(graph_at selected j ann u A false) /\
 Typed ε(witness selected j ann u A true)(graph_at selected j ann u A true).
Proof. split;apply witness_typed. Qed.
Print Assumptions witness_typed.
Print Assumptions original_beta.
Print Assumptions residual_evaluation.
Print Assumptions both_graphs_without_argument_analysis.
End ResourceAnalysisEraseRealization.
