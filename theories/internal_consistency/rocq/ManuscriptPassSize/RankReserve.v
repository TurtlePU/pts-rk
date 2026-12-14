(** One cut tower can pay for source formation by serialized length and
    then run degrees priced by the original, uncompressed proof code. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticNumeralDeductions ArithmeticNumeralExponent
 ArithmeticTreeCodes ArithmeticCutCubicHeight ArithmeticCutTreeBudget ArithmeticTraceCutWorkspace ArithmeticWorkerBodyCut
 ArithmeticHalvingDeductions ArithmeticHalvingOrder ArithmeticTypedSourceRankedRootReserve ArithmeticTypedSourceTreeViews
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticBinaryLength ArithmeticRawExponentBudget ArithmeticSuccessorDeductions.
From ManuscriptPassSize Require Import StageBudget TraceWindow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation half := ArithmeticHalvingDeductions.half.
Local Abbreviation cube := ArithmeticTypedSourceRankedRootReserve.full.
Local Abbreviation root := ArithmeticTypedSourceTreeViews.root_point.

Lemma doubled_source G l (large:derives G (Le (numeral 2) (Succ l))) :
 derives G (Le (Add (source_levels l) (source_levels l)) (ArithmeticCutCubicHeight.height l)).
Proof.
 eapply transitive with (t:=last (source_levels l) (numeral 814) l (Exp (numeral 13)));
   [apply ArithmeticAdditionCancellation.extend_right|].
 apply fits; [exact large|apply source_room| | |apply reflexive].
 - eapply right_equality; [apply symmetry,ArithmeticNumeralExponent.power|].
   apply ArithmeticNumeralDeductions.order. change (814<=2048). lia.
 - eapply transitive; [apply successor_right,reflexive|].
   apply ArithmeticRawExponentBudget.factor_right,ArithmeticSuccessorDeductions.successor_monotone,zero.
Qed.

Lemma joint G x y a (X:derives G (Le (Add x x) a)) (Y:derives G (Le (Add y y) a)) :
 derives G (Le (Add x y) a).
Proof.
 eapply or_elim; [apply (ArithmeticDiscreteOrder.compare G x y)| |].
 - eapply transitive; [apply ArithmeticAdditionOrder.left_monotone,here|apply under;exact Y].
 - eapply transitive; [apply ArithmeticAdditionOrder.right_monotone,ArithmeticCallBounds.forget_successor,here|apply under;exact X].
Qed.

Definition span l c := Add (source_levels l) (cube c).
Theorem positions G W R p c t l h i (raw:derives G (model W R (Succ W)))
 (proof:derives G (root W R p c t l)) (trace:derives G (Le (Add p p) W))
 (high:derives G (half W h)) (quarter:derives G (half h i)) :
 derives G (And (Le (Add i (span l c)) h) (Le W (Exp i))).
Proof.
 pose proof (ArithmeticCutTreeBudget.length_bound _ _ _ _ _ _ _ raw proof) as L.
 assert (large:derives G (Le (numeral 64) l)) by
  (eapply transitive;[apply (ArithmeticNumeralDeductions.order 76 64);lia|exact L]).
 assert (two:derives G (Le (numeral 2) (Succ l))) by
  (apply successor_right;eapply transitive;[apply (ArithmeticNumeralDeductions.order 64 2);lia|exact large]).
 pose proof (and_right _ _ _ (ArithmeticBinaryLength.binary_lower _ _ _ _ _ _ raw (and_left _ _ _ proof))) as bits.
 assert (ph:derives G (Le p h)) by
  (apply ArithmeticHalvingOrder.double_cancel;eapply transitive;[exact trace|apply ArithmeticHalvingOrder.upper,high]).
 assert (small:derives G (Le (ArithmeticCutCubicHeight.height l) i)) by
  (eapply ArithmeticCutCubicHeight.below_half;[exact large|eapply transitive;[exact bits|exact ph]|exact quarter]).
 pose proof (ArithmeticTypedSourceRankedRootReserve.eight _ _ _ _ _ raw (and_right _ _ _ proof)) as eight.
 assert (four:derives G (Le (Add (Add (cube c) (cube c)) (Add (cube c) (cube c))) h)) by
  (apply ArithmeticHalvingOrder.double_cancel;eapply transitive;[exact eight|apply ArithmeticHalvingOrder.upper,high]).
 apply and_intro.
 - eapply transitive; [|exact (ArithmeticHalvingOrder.lower _ _ _ quarter)].
   apply ArithmeticAdditionOrder.right_monotone,joint.
   + eapply transitive; [apply doubled_source,two|exact small].
   + apply ArithmeticHalvingOrder.double_cancel;eapply transitive;[exact four|apply ArithmeticHalvingOrder.upper,quarter].
 - eapply and_right; exact (ArithmeticTraceCutWorkspace.budget _ _ _ _ _ _ high quarter large bits trace).
Qed.
Print Assumptions positions.
