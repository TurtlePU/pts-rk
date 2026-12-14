(** Budget one setup block and one fixed block for each literal degree,
    including the successor of the largest grade in the physical proof. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticNumeralDeductions
 ArithmeticNumeralExponent ArithmeticProductComparison ArithmeticMultiplicationLaws ArithmeticAdditionAssociativity
 ArithmeticExponentLaws ArithmeticAdditionOrder ArithmeticTowerFixedIteration ArithmeticSuccessorDeductions
 ArithmeticSourceRootReserve ArithmeticTypedSourceTreeViews ArithmeticCheckerFacts.
From ManuscriptPassSize Require StageBudget TraceWindow RankReserve RankWindow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation rate := StageBudget.rate.
Local Abbreviation cube c := (Mul c (Mul c c)).

Lemma multiplier G c (large:derives G (Le (numeral 256) c)) :
 derives G (Le (Add rate rate) (Mul c c)).
Proof.
 assert (six:derives G (Le (Exp (numeral 6)) c)).
 { eapply left_equality;[apply symmetry,ArithmeticNumeralExponent.power|].
   eapply transitive;[apply (ArithmeticNumeralDeductions.order 256 64);lia|exact large]. }
 eapply left_equality;[apply arithmetic,exponent_successor|].
 eapply left_equality with (s:=Mul (Exp (numeral 6)) (Exp (numeral 6))).
 - eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticExponentLaws.sum|].
   apply exponential,ArithmeticNumeralDeductions.add.
 - apply ArithmeticProductComparison.monotone;exact six.
Qed.

Lemma reserve G c k (large:derives G (Le (numeral 256) c)) (stages:derives G (Le k (Succ c))) :
 derives G (Le (Mul rate (Succ k)) (cube c)).
Proof.
 assert (add2:derives G (Le (Succ (Succ c)) (Add c c))).
 { eapply left_equality;[apply symmetry, (ArithmeticTowerFixedIteration.advance_add 2)|].
   apply ArithmeticAdditionOrder.right_monotone;eapply transitive;[apply (ArithmeticNumeralDeductions.order 256 2);lia|exact large]. }
 eapply transitive with (t:=Mul rate (Add c c));[apply ArithmeticProductComparison.monotone;[apply reflexive|
   eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,stages|exact add2]]|].
 eapply left_equality;[apply symmetry,ArithmeticMultiplicationLaws.distribute_right|].
 eapply left_equality;[apply ArithmeticMultiplicationLaws.distribute_left|].
 eapply left_equality;[apply ArithmeticMultiplicationLaws.commutative|].
 apply ArithmeticProductComparison.monotone;[apply reflexive|apply multiplier,large].
Qed.

Definition index start l k := Add (Add start (TraceWindow.source_levels l)) (Mul rate (Succ k)).
Lemma fits G W R p c t l h M b T start v k (given:derives G (RankWindow.input W R p c t l h M b T start v))
 (stages:derives G (Le k (Succ c))) : derives G (Le (index start l k) h).
Proof.
 pose (raw:=and_left _ _ _ given).
 pose (proof:=and_left _ _ _ (and_right _ _ _ given)).
 pose (frame:=and_right _ _ _ (and_right _ _ _ given)).
 eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
 eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.right_monotone|
  exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ frame)))].
 apply reserve;[exact (ArithmeticSourceRootReserve.large _ _ _ _ _ raw (and_right _ _ _ proof))|exact stages].
Qed.
Print Assumptions reserve.
Print Assumptions fits.
