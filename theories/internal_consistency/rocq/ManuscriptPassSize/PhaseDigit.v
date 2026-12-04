(** The numerical room exposed to recursive comparison and typing. Each
    strict decrease uses one fixed block of the same original tower. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From ManuscriptPassSize Require SourcePhases SourceSlots RankWindow.
From PTSrk.SelfConsistency Require Import ArithmeticTowerFixedIteration ArithmeticTermTowerBounds
 ArithmeticAdditionAssociativity ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticSuccessorDeductions
 ArithmeticMultiplicationOrder ArithmeticNumeralDeductions ArithmeticNumeralExponent
 ArithmeticSourceWindowBudget ArithmeticBoundedDigits ArithmeticTowerSyntax.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation at_slot:=SourcePhases.typing.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Lemma ordered G base i j (le:derives G(Le i j)):
 derives G(Le(at_slot base i)(at_slot base j)).
Proof. apply ArithmeticAdditionOrder.right_monotone,ArithmeticMultiplicationOrder.right_monotone,le. Qed.
Lemma distance G base i k (price:k<=2^14):
 derives G(Le(ArithmeticTowerFixedIteration.advance k(at_slot base i))(at_slot base(Succ i))).
Proof.
 eapply left_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|].
 eapply transitive with(t:=Add(at_slot base i)SourceSlots.block).
 - apply ArithmeticAdditionOrder.right_monotone;eapply right_equality;[apply symmetry,ArithmeticNumeralExponent.power|apply ArithmeticNumeralDeductions.order,price].
 - eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
   eapply right_equality;[apply addition_right,symmetry,arithmetic,multiplication_successor|apply reflexive].
Qed.
Theorem reserve G height M b T base i j x y k (price:k<=2^14)
 (sg:derives G(ArithmeticTowerSyntax.segment height M b T))(next:derives G(Le(Succ i)j))
 (fits:derives G(Le(at_slot base j)height))(old:derives G(digit T b(at_slot base i)x))
 (new:derives G(digit T b(at_slot base j)y)):derives G(Le(ArithmeticTermTowerBounds.iterate k x)y).
Proof.
 eapply ArithmeticSourceWindowBudget.repeated;[exact sg| |exact fits|exact old|exact new].
 exact(transitive _ _ _ _ (distance G base i k price)(ordered G base _ _ next)).
Qed.
Lemma above_source G start l c:
 derives G(Le(SourcePhases.compare_base start l c)(SourcePhases.typing_base start l c)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Qed.
Lemma above_comparison G start l c:
 derives G(Le(SourcePhases.typing_base start l c)(SourcePhases.open_base start l c)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Qed.
Lemma open_fits G W R p c t l h M b T start v
 (frame:derives G(RankWindow.input W R p c t l h M b T start v)):
 derives G(Le(SourcePhases.open_base start l c)h).
Proof.
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact(SourcePhases.fits _ _ _ _ _ _ _ _ _ _ _ _ _ Zero frame (zero _ _))].
Qed.
Theorem typing_fits G W R p c t l h M b T start v m
 (frame:derives G(RankWindow.input W R p c t l h M b T start v))(nodes:derives G(Le m(Succ c))):
 derives G(Le(at_slot(SourcePhases.typing_base start l c)m)h).
Proof. exact(transitive _ _ _ _ (ordered G _ _ _ nodes)(open_fits _ _ _ _ _ _ _ _ _ _ _ _ _ frame)). Qed.
Theorem comparison_fits G W R p c t l h M b T start v r
 (frame:derives G(RankWindow.input W R p c t l h M b T start v))(nodes:derives G(Le r(Add c c))):
 derives G(Le(SourcePhases.comparison(SourcePhases.compare_base start l c)r)h).
Proof.
 eapply transitive;[exact(ordered G _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ nodes))|].
 exact(transitive _ _ _ _ (above_comparison G start l c)(open_fits _ _ _ _ _ _ _ _ _ _ _ _ _ frame)).
Qed.
Print Assumptions reserve.
Print Assumptions comparison_fits.
Print Assumptions typing_fits.
