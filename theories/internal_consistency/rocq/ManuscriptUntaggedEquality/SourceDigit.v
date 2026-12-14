(** The actual tower digit assigned to a source occurrence and its strictly
    smaller premises. The physical proof code provides the stage index. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From ManuscriptPassSize Require SourceSlots RankWindow.
From PTSrk.SelfConsistency Require Import ArithmeticTowerFixedIteration ArithmeticSourceWindowBudget
 ArithmeticMultiplicationOrder ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticAdditionCancellation
 ArithmeticNumeralDeductions ArithmeticNumeralExponent ArithmeticBoundedDigits ArithmeticTermTowerBounds.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation pos := SourceSlots.source.
Local Abbreviation digit := ArithmeticBoundedDigits.digitF.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation advance := ArithmeticTowerFixedIteration.advance.

Lemma monotone G start l i j (ij : derives G (Le i j)) :
 derives G (Le (pos start l i) (pos start l j)).
Proof. apply ArithmeticAdditionOrder.right_monotone, ArithmeticMultiplicationOrder.right_monotone, ij. Qed.

Lemma distance G start l i k (small : k <= 2^14) :
 derives G (Le (advance k (pos start l i)) (pos start l (Succ i))).
Proof.
 eapply left_equality; [apply symmetry, ArithmeticTowerFixedIteration.advance_add|].
 eapply transitive with (t := Add (pos start l i) SourceSlots.block).
 - apply ArithmeticAdditionOrder.right_monotone. eapply right_equality;
   [apply symmetry, ArithmeticNumeralExponent.power|apply ArithmeticNumeralDeductions.order, small].
 - eapply left_equality; [apply symmetry, ArithmeticAdditionAssociativity.associative|].
   eapply right_equality; [apply addition_right, symmetry, arithmetic, multiplication_successor|apply reflexive].
Qed.

Theorem reserve G W R p c t l h M b T start v i j z next k (small : k <= 2^14)
 (frame : derives G (RankWindow.input W R p c t l h M b T start v))
 (prior : derives G (Le (Succ i) j)) (within : derives G (Le j (Succ c)))
 (source : derives G (digit T b (pos start l i) z))
 (target : derives G (digit T b (pos start l j) next)) :
 derives G (Le (it k z) next).
Proof.
 pose (segment := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ frame))).
 pose (end_fits := SourceSlots.fits G W R p c t l h M b T start v j Zero frame within (zero _ _)).
 eapply ArithmeticSourceWindowBudget.repeated; [exact segment| | |exact source|exact target].
 - exact (transitive _ _ _ _ (distance G start l i k small)
          (monotone G start l (Succ i) j prior)).
 - eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|exact end_fits].
Qed.
Print Assumptions reserve.
