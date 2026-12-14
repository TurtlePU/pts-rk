(** The source elaborator may use separate original tables for scopes and
    for six-rule typing. Both rows refer to one subject and one certificate. *)
From Stdlib Require Import List.
From ManuscriptHeightEquality Require Resources TraceEntry.
From ManuscriptObservationCost Require Import CostProgram.
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require PriorOccurrence SourceDigit.
From ManuscriptPassSize Require SourceSlots SourcePhases PhaseDigit.
From ManuscriptRoundTerminal Require Phased.
From ManuscriptRoundPropagation Require Actions.
From ManuscriptProbeSeed Require SeedAllocation.
From ManuscriptProbeTelescope Require ClosedProbe.
From ManuscriptProbeEntry Require ProbeApplication.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptArithmeticTyping Require HeadFacts TypingProgram TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticWorkerBodyEnvironment
 ArithmeticTypedSourceTreeViews ArithmeticSuccessorDeductions ArithmeticAdditionCancellation
 ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCallSyntax ArithmeticBoundedDigitSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation raw W R := (model W R (Succ W)).
Definition mark (a : nat -> term) z := ArithmeticBoundedDigits.digitF (a 14) (a 13)
 (SourcePhases.open_base (a 15) (a 10) (a 8)) z.

Lemma paid G a z (source : derives G (TraceEntry.entry a)) (last : derives G (mark a z)) :
 derives G (Le (a 17) z).
Proof.
 pose (frame := and_left _ _ _ source).
 pose (env := and_left _ _ _ (and_right _ _ _ source)).
 pose (fixed := Resources.fixed _ a env).
 eapply ArithmeticWorkerBodyEnvironment.digit_order; [exact (Resources.tower _ a env)| |
    exact (PhaseDigit.open_fits _ _ _ _ _ _ _ _ _ _ _ _ _ frame)|
    exact (and_left _ _ _ (and_right _ _ _ fixed))|exact last].
 eapply transitive; [apply SourceDigit.monotone; apply ArithmeticSuccessorDeductions.successor_monotone,zero|].
 eapply transitive; [apply PhaseDigit.above_source|apply PhaseDigit.above_comparison].
Qed.

(** b contains the raw scope table, the cap table over it, the label table,
    the raw typing table and the six table over it, each as width and code. *)
Definition tables (b : nat -> term) z :=
 And (raw (b 0) (b 1)) (And (DegreeCaps.table (b 2) (b 0) (b 1) (b 3))
 (And (CertificateLabels.model (b 4) (b 5)) (And (raw (b 6) (b 7))
 (And (TypingProgram.model (b 8) (b 7) (Succ (b 6)) (b 9))
 (And (Le (b 0) z) (And (Le (b 2) z) (And (Le (b 4) z) (And (Le (b 6) z) (Le (b 8) z))))))))).
Lemma mark_ren a z f : rename_formula f (mark a z) = mark (act f a) (rename_term f z).
Proof.
 unfold mark; rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename.
 unfold SourcePhases.open_base,SourcePhases.typing,SourcePhases.typing_base,SourcePhases.comparison,
   SourcePhases.compare_base,SourcePhases.twice.
 cbn [rename_term]; rewrite PriorOccurrence.pos_ren; unfold SourceSlots.block; cbn [rename_term];
   rewrite ArithmeticCallSyntax.numeral_rename; reflexivity.
Qed.
Lemma tables_ren b z f : rename_formula f (tables b z) = tables (act f b) (rename_term f z).
Proof.
 unfold tables; cbn [rename_formula]; rewrite !model_rename,SeedAllocation.cap_ren,
   SeedAllocation.label_ren,TypingViews.model_ren; reflexivity.
Qed.
Definition rows (b : nat -> term) c cert s h :=
 And (fact (b 1) (Succ (b 0)) Scope [Zero;s]) (And (fact (b 1) (Succ (b 0)) Scope [Zero;h])
 (And (DegreeCaps.cap (b 2) (b 3) s h c c) (CertificateLabels.paired (b 4) (b 5) (b 8) (b 9)
   Zero HeadFacts.empty HeadFacts.empty cert s h ProbeApplication.bottom (Succ Zero)))).

Theorem exclude (preserve : Actions.preserve_positive) (lower : Actions.lower_peak)
 G a b z cert s h (entry : derives G (TraceEntry.entry a)) (stage : derives G (mark a z))
 (models : derives G (tables b z)) (out : derives G (rows b (a 8) cert s h)) : derives G Bot.
Proof.
 pose (frame := and_left _ _ _ entry).
 pose (caps := and_right _ _ _ models).
 pose (labels := and_right _ _ _ caps).
 pose (raw0 := and_right _ _ _ labels).
 pose (six := and_right _ _ _ raw0).
 pose (sizes := and_right _ _ _ six).
 pose (rest := and_right _ _ _ sizes).
 pose (last := and_right _ _ _ rest).
 pose (both := and_right _ _ _ (and_right _ _ _ out)).
 pose (typed := and_right _ _ _ both).
 eapply (Phased.from_source preserve lower G (a 20) (a 21) (a 7) (a 8) (a 9) (a 10)
   (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) z cert s h
   (b 8) (b 9) (b 6) (b 7) (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) frame stage).
 - apply and_intro; [exact (and_left _ _ _ models)|].
   apply and_intro; [exact (and_left _ _ _ caps)|]. apply and_intro; [exact (and_left _ _ _ labels)|].
   apply and_intro; [exact (and_left _ _ _ sizes)|]. apply and_intro; [exact (and_left _ _ _ rest)|].
   apply and_intro; [exact (and_left _ _ _ last)|]. apply and_intro; [exact (and_left _ _ _ out)|].
   apply and_intro; [exact (and_left _ _ _ (and_right _ _ _ out))|].
   exact (and_intro _ _ _ (and_left _ _ _ both) (and_right _ _ _ typed)).
 - exact (and_right _ _ _ (and_right _ _ _ last)).
 - exact (and_left _ _ _ (and_right _ _ _ last)).
 - exact (and_left _ _ _ raw0).
 - exact (and_left _ _ _ six).
 - exact (and_left _ _ _ typed).
Qed.
Print Assumptions paid.
Print Assumptions exclude.
