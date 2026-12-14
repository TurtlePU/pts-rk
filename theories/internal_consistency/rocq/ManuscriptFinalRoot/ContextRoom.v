(** Pay the context-write fee from the original occurrence digit, including
    under a binder where the transformed telescopes have grown. *)
From Stdlib Require Import Lia.
From ManuscriptWholePair Require Request.
From ManuscriptFormationJoin Require SelectedRoot.
From ManuscriptHeightEquality Require Resources TraceEntry.
From ManuscriptPassSize Require PhaseDigit.
From ManuscriptUntaggedEquality Require SourceDigit.
From ManuscriptSourceTyping Require PhysicalWrites.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyEnvironment
 ArithmeticTermTowerBounds ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m := (derives G (Le n m)).

Theorem stage G e c u (entry : derives G (TraceEntry.entry e))
 (occ : le G c (e 8)) (digit : derives G (Request.stage e c u)) :
 le G (it 512 (e 0)) u.
Proof.
 pose (frame := and_left _ _ _ entry).
 pose (env := and_left _ _ _ (and_right _ _ _ entry)).
 pose (fixed := Resources.fixed _ e env).
 pose (room := and_right _ _ _ (and_right _ _ _ fixed)).
 pose (paid := transitive _ _ _ _ (SelectedRoot.fee G (e 0))
   (transitive _ _ _ _ (and_left _ _ _ room)
    (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ room))))).
 pose (fit := PhaseDigit.typing_fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame
   (ArithmeticSuccessorDeductions.successor_monotone _ _ _ occ)).
 eapply transitive; [exact paid|].
 eapply ArithmeticWorkerBodyEnvironment.digit_order;
   [exact (Resources.tower _ _ env)| |exact fit|
    exact (and_left _ _ _ (and_right _ _ _ fixed))|exact digit].
 eapply transitive; [apply SourceDigit.monotone,ArithmeticSuccessorDeductions.successor_monotone,zero|].
 eapply transitive; [apply PhaseDigit.above_source|apply ArithmeticAdditionCancellation.extend_right].
Qed.

Theorem write_fee G e c u b (entry : derives G (TraceEntry.entry e))
 (occ : le G c (e 8)) (digit : derives G (Request.stage e c u))
 (base : le G b (it 256 (e 0))) : le G (PhysicalWrites.width b) u.
Proof.
 eapply transitive; [apply (ArithmeticTermTowerBounds.monotone 256),base|].
 exact (stage G e c u entry occ digit).
Qed.
Print Assumptions stage.
Print Assumptions write_fee.
