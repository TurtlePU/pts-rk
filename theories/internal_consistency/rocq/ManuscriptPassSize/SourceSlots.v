(** Reserve disjoint positions on the original tower for a recursive
    source elaborator, the fresh application and the recorded passes. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticNumeralDeductions
 ArithmeticNumeralExponent ArithmeticProductComparison ArithmeticMultiplicationLaws ArithmeticAdditionAssociativity
 ArithmeticExponentLaws ArithmeticAdditionOrder ArithmeticTowerFixedIteration ArithmeticSuccessorDeductions
 ArithmeticSourceRootReserve ArithmeticTypedSourceTreeViews ArithmeticCheckerFacts.
From ManuscriptPassSize Require StageBudget TraceWindow RankWindow LiteralStages.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition block:=Exp(numeral 14).
Definition source start l m:=Add(Add start(TraceWindow.source_levels l))(Mul block m).
Definition end_position start l m k:=Add(source start l m)(Mul StageBudget.rate (Succ k)).
Local Definition combined:=Exp(numeral 15).

Local Lemma factor G c (C:derives G(Le(numeral 256)c)):derives G(Le(Add combined combined)(Mul c c)).
Proof.
 assert (eight:derives G(Le(Exp(numeral 8))c)) by(eapply left_equality;[apply symmetry,ArithmeticNumeralExponent.power|exact C]).
 eapply left_equality;[apply arithmetic,exponent_successor|].
 eapply left_equality with (s:=Mul(Exp(numeral 8))(Exp(numeral 8))).
 - eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticExponentLaws.sum|].
   apply exponential,ArithmeticNumeralDeductions.add.
 - apply ArithmeticProductComparison.monotone;eassumption.
Qed.
Local Lemma twice G c (C:derives G(Le(numeral 256)c)):derives G(Le(Succ(Succ c))(Add c c)).
Proof. eapply left_equality;[apply symmetry,(ArithmeticTowerFixedIteration.advance_add 2)|].
 apply ArithmeticAdditionOrder.right_monotone;eapply transitive;[apply(ArithmeticNumeralDeductions.order 256 2);lia|exact C]. Qed.

Lemma reserve G c m k (C:derives G(Le(numeral 256)c))(M:derives G(Le m(Succ c)))(K:derives G(Le k(Succ c))):
 derives G(Le(Add(Mul block m)(Mul StageBudget.rate(Succ k)))(Mul c(Mul c c))).
Proof.
 eapply transitive with (t:=Add(Mul block(Add c c))(Mul block(Add c c))).
 - apply ArithmeticAdditionOrder.monotone;apply ArithmeticProductComparison.monotone.
   + apply reflexive.
   + eapply transitive;[apply successor_right,M|apply twice,C].
   + apply ArithmeticExponentLaws.monotone,ArithmeticNumeralDeductions.order;lia.
   + eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,K|apply twice,C].
 - eapply left_equality;[apply ArithmeticMultiplicationLaws.distribute_left|].
   eapply left_equality;[apply ArithmeticEquality.multiplication_left,arithmetic,exponent_successor|].
   change(derives G(Le(Mul combined(Add c c))(Mul c(Mul c c)))).
   eapply left_equality;[apply symmetry,ArithmeticMultiplicationLaws.distribute_right|].
   eapply left_equality;[apply ArithmeticMultiplicationLaws.distribute_left|].
   eapply left_equality;[apply ArithmeticMultiplicationLaws.commutative|].
   apply ArithmeticProductComparison.monotone;[apply reflexive|apply factor,C].
Qed.
Theorem fits G W R p c t l h M b T start v m k
 (input:derives G(RankWindow.input W R p c t l h M b T start v))
 (source_nodes:derives G(Le m(Succ c)))(pass_count:derives G(Le k(Succ c))):
 derives G(Le(end_position start l m k)h).
Proof.
 pose(raw:=and_left _ _ _ input);pose(root:=and_left _ _ _ (and_right _ _ _ input)).
 pose(frame:=and_right _ _ _ (and_right _ _ _ input)).
 unfold end_position,source.
 eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
 eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
 eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.right_monotone|
 exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ frame)))].
 apply reserve;[exact(ArithmeticSourceRootReserve.large _ _ _ _ _ raw (and_right _ _ _ root))|exact source_nodes|exact pass_count].
Qed.
Print Assumptions reserve.
Print Assumptions fits.
