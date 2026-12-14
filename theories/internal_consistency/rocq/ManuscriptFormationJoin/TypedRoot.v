(** Specialize the source induction at the canonical classifier. The
    existential certificate it supplies is the one used on the probe tape. *)
From Stdlib Require Import List.
From ManuscriptSourceSix Require TypingGoal PhysicalConversion SignedRows.
From ManuscriptMeasuredBottom Require Tagged.
From ManuscriptBottomFormation Require Original Classifier.
From ManuscriptSourceExit Require RootRows.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptRoundPropagation Require Actions.
From ManuscriptProbeEntry Require ProbeApplication.
From ManuscriptArithmeticTyping Require HeadFacts.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticSourceModelWitnesses ArithmeticTypedSourceTreeViews ArithmeticCheckerFacts ArithmeticTreeCodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation empty := HeadFacts.empty.
Local Abbreviation bottom := ArithmeticTypedSourceTreeViews.bottom_type.
Definition env (a b : nat -> term) tags i :=
 nth i [a 0;a 1;tags;b 0;b 1;b 2;b 3;a 8] Zero.

Theorem from_payload (preserve : Actions.preserve_positive) (lower : Actions.lower_peak)
 G a b tags z (entry : derives G (TraceEntry.entry a)) (stage : derives G (RootRows.mark a z))
 (models : derives G (RootRows.tables b z))
 (result : derives G (TypingGoal.payload (env a b tags) (b 8) (b 9) (b 4) (b 5) Zero empty empty
   (a 8) ProbeApplication.bottom (Succ Zero))) : derives G Bot.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate; [|exact result].
 match goal with |- derives (?F :: ?C) _ =>
   pose (m := ArithmeticSourceModelWitnesses.under_block 3 G (TypingGoal.cap (env a b tags) (b 8)) F);
   pose (data := here C F) end.
 pose proof (m _ entry) as frame; rewrite TraceEntry.entry_ren in frame.
 pose proof (m _ stage) as mark; rewrite RootRows.mark_ren in mark.
 pose proof (m _ models) as tables; rewrite RootRows.tables_ren in tables.
 pose (joined := and_left _ _ _ data).
 pose (scopes := and_right _ _ _ (and_left _ _ _ joined)).
 eapply (RootRows.exclude preserve lower _ _ _ _ (Var 0) (Var 2) (Var 1) frame mark tables).
 apply and_intro; [exact (and_left _ _ _ scopes)|].
 apply and_intro; [exact (and_right _ _ _ scopes)|].
 exact (and_intro _ _ _ (and_right _ _ _ joined) (and_right _ _ _ data)).
Qed.

Theorem from_lift (preserve : Actions.preserve_positive) (lower : Actions.lower_peak)
 G a b tags z (entry : derives G (TraceEntry.entry a)) (stage : derives G (RootRows.mark a z))
 (models : derives G (RootRows.tables b z)) (tagged : derives G (Tagged.pair a tags))
 (general : derives G (TypingGoal.lift (env a b tags) (b 8) (b 9) (b 4) (b 5)
    Zero empty empty (a 8) (nc 0) empty (a 9) bottom z)) : derives G Bot.
Proof.
 pose (point := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ entry)))).
 pose (canonical := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ tagged))).
 eapply (from_payload preserve lower G a b tags z entry stage models).
 eapply (TypingGoal.specialize _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   (nc 1) Original.proof ProbeApplication.bottom SubjectTags.zero_sort (Succ Zero) general).
 - intros i _; exact (transitive _ _ _ _ (Tagged.fits _ _ _ entry tagged i) (RootRows.paid _ _ _ entry stage)).
 - exact (and_right _ _ _ point).
 - exact canonical.
Qed.
Print Assumptions from_payload.
Print Assumptions from_lift.
