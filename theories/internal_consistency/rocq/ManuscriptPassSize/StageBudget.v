(** Slot arithmetic for a fixed number of tower levels per degree. The
    source root and doubled cut supply a tower covering the last slot. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticMultiplicationLaws ArithmeticProductComparison ArithmeticTreeCodes ArithmeticNumeralDeductions
 ArithmeticCheckerFacts ArithmeticTypedSourceTreeViews ArithmeticCutTreeBudget ArithmeticCutCubicHeight
 ArithmeticTowerSyntax ArithmeticWorkerBodyCut ArithmeticBinaryLength ArithmeticHalvingDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.

Definition slots l := Mul (Succ l) (Succ l).
Definition rate := Exp (numeral 11).
Definition initial l := Mul rate (slots l).
Definition last base stride stages reserve := Add (Add base (Mul stride stages)) reserve.

Lemma fits G l base stride stages reserve (large : derives G (Le (numeral 2) (Succ l)))
 (start : derives G (Le base (initial l))) (cost : derives G (Le stride rate))
 (count : derives G (Le stages (slots l))) (tail : derives G (Le reserve (Exp (numeral 13)))) :
 derives G (Le (last base stride stages reserve) (ArithmeticCutCubicHeight.height l)).
Proof.
 apply ArithmeticAdditionOrder.monotone; [|exact tail].
 eapply transitive with (t:=Add (initial l) (initial l));
   [apply ArithmeticAdditionOrder.monotone; [exact start|apply ArithmeticProductComparison.monotone;assumption]|].
 eapply left_equality; [apply ArithmeticMultiplicationLaws.distribute_right|].
 apply ArithmeticProductComparison.monotone; [apply reflexive|].
 eapply left_equality; [apply symmetry,ArithmeticWorkerBodyCut.two_times|].
 apply ArithmeticProductComparison.monotone; [exact large|apply reflexive].
Qed.

Lemma from_root G V R p c t l base stride stages reserve
 (raw : derives G (ArithmeticCheckerFacts.model V R (Succ V)))
 (tree : derives G (ArithmeticTypedSourceTreeViews.root_point V R p c t l))
 (cut : derives G (ArithmeticCutTreeBudget.cut p))
 (start : derives G (Le base (initial l))) (cost : derives G (Le stride rate))
 (count : derives G (Le stages (slots l))) (tail : derives G (Le reserve (Exp (numeral 13)))) :
 derives G (ArithmeticCutTreeBudget.supplied (last base stride stages reserve)).
Proof.
 pose proof (ArithmeticCutTreeBudget.length_bound _ _ _ _ _ _ _ raw tree) as L.
 assert (big : derives G (Le (numeral 64) l)) by
   (eapply transitive; [apply (ArithmeticNumeralDeductions.order 76 64);lia|exact L]).
 assert (two : derives G (Le (numeral 2) (Succ l))) by
   (apply successor_right; eapply transitive; [apply (ArithmeticNumeralDeductions.order 64 2);lia|exact big]).
 pose proof (fits _ _ _ _ _ _ two start cost count tail) as F.
 pose proof (and_right _ _ _ (ArithmeticBinaryLength.binary_lower _ _ _ _ _ _ raw (and_left _ _ _ tree))) as bits.
 rewrite ArithmeticCutTreeBudget.cut_shape in cut.
 eapply ex_elim; [exact cut|]. unfold shift_formula,ArithmeticCutTreeBudget.supplied.
 rewrite ArithmeticCutTreeBudget.at_value_rename.
 apply (ArithmeticCutTreeBudget.prefix _ 0); [eapply and_right;apply here|].
 eapply transitive; [apply under;exact (renaming _ _ S F)|].
 eapply ArithmeticCutCubicHeight.below_half; [apply under;exact (renaming _ _ S big)|
   apply under;exact (renaming _ _ S bits)|eapply and_left;apply here].
Qed.
Print Assumptions fits.
Print Assumptions from_root.
