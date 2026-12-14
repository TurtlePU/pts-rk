(** Read the final physical digit of the literal probe run. Both premises of
    terminal separation refer to its one subject and its one six-rule table. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSourceModelWitnesses
 ArithmeticTowerSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticAdditionCancellation.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassSize Require RankWindow SourceSlots.
From ManuscriptPassRounds Require RoundSlot.
From ManuscriptProbeTelescope Require ClosedProbe.
From ManuscriptProbeSeed Require SeedAllocation.
From ManuscriptSeedEntry Require Entry OpenState.
From ManuscriptRoundPropagation Require Actions Iteration.
From ManuscriptOpenRounds Require OpenBase OpenRun.
From ManuscriptTerminalSeparation Require StoppedContradiction.
From ManuscriptRoundTerminal Require ProbeIndex.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation left_part := and_left.
Local Abbreviation right_part := and_right.
Local Abbreviation digit := ArithmeticBoundedDigits.digitF.

Theorem exclude G e (run:derives G (OpenRun.result e)) : derives G Bot.
Proof.
 eapply (OpenRun.use _ _ Bot run);intros J f move R bound rounds.
 eapply (Iteration.open_final _ _ _ Bot rounds);intros K g lift tape x last.
 eapply (Iteration.read_terminal _ _ _ _ Bot (right_part _ _ _ last)).
 intros L h push a bank point selected fits models evidence stopped.
 pose(raw:=left_part _ _ _ models).
 pose(six:=left_part _ _ _ (right_part _ _ _ models)).
 pose(typed:=left_part _ _ _ (left_part _ _ _ evidence)).
 eapply StoppedContradiction.exclude;[exact raw|exact six| |exact typed|exact stopped].
 exact(ProbeIndex.from_typing _ _ _ _ _ _ _ _ _ _ _ raw six typed).
Qed.

(** Obtain the setup digit from the very same tower. The source-side input
    is bounded at its source-end digit, before the 2048-position setup. *)
Theorem from_seed (preserve:Actions.preserve_positive)(lower:Actions.lower_peak)
 G W R check c t len ht M b T start v nodes z cert s h
 (frame:derives G (RankWindow.input W R check c t len ht M b T start v))
 (count:derives G (Le nodes (Succ c)))
 (source_digit:derives G (digit T b (SourceSlots.source start len nodes) z))
 (seed:derives G (OpenState.packet (OpenState.budget z) cert s h c)) : derives G Bot.
Proof.
 pose(first:=OpenBase.adjusted start len nodes).
 pose(segment:=left_part _ _ _ (right_part _ _ _ (right_part _ _ _ frame))).
 assert(fit:derives G (Le first ht)).
 { eapply transitive;[exact(ArithmeticAdditionCancellation.extend_right G first (Mul RoundSlot.rate (Succ c)))|].
   eapply left_equality;[apply ArithmeticEquality.symmetry,OpenBase.last_at|
     exact(SourceSlots.fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame count (reflexive _ _))]. }
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ _ Bot segment fit);intros J f pv move bound setup.
 pose proof(move _ frame) as frame';rewrite OpenRun.frame_ren in frame'.
 pose proof(move _ source_digit) as old;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in old.
 pose proof(move _ seed) as paid;rewrite OpenState.packet_ren,Entry.budget_ren in paid.
 eapply exclude. eapply (OpenBase.from_source_end preserve lower);
 [exact frame'|exact(move _ count)|exact old|exact setup|exact paid].
Qed.

(** Source-facing form. The six-rule proof number is exactly the number in
    the source label row. Raw and six widths may differ from the cap and label
    widths. All five input widths are funded by the source-end digit z. *)
Theorem from_source (preserve:Actions.preserve_positive)(lower:Actions.lower_peak)
 G W R check c t len ht M b T start v nodes z cert s h
 V0 H0 W0 R0 W1 R1 V1 D L K
 (frame:derives G (RankWindow.input W R check c t len ht M b T start v))
 (count:derives G (Le nodes (Succ c)))
 (source_digit:derives G (digit T b (SourceSlots.source start len nodes) z))
 (source:derives G (SeedAllocation.source z W1 R1 V1 D L K cert s h c))
 (six_width:derives G (Le V0 z))(raw_width:derives G (Le W0 z))
 (raw:derives G (ArithmeticCheckerFacts.model W0 R0 (Succ W0)))
 (six:derives G (TypingProgram.model V0 R0 (Succ W0) H0))
 (closed:derives G (ClosedProbe.closed V0 H0 cert s)) : derives G Bot.
Proof.
 eapply(from_seed preserve lower);[exact frame|exact count|exact source_digit|].
 exact(Entry.at_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ source six_width raw_width raw six closed).
Qed.

Print Assumptions exclude.
Print Assumptions from_seed.
Print Assumptions from_source.
