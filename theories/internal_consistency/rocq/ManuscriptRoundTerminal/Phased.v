(** Start the literal probe run after all three source phases. The extra
    setup digit pays the opened certificate before the first pass. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSourceModelWitnesses
 ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticAdditionAssociativity ArithmeticAdditionOrder ArithmeticAdditionCancellation.
From ManuscriptPassSize Require RankWindow SourcePhases.
From ManuscriptPassRounds Require RoundSlot.
From ManuscriptSeedEntry Require Entry Slot OpenState.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptProbeTelescope Require ClosedProbe.
From ManuscriptProbeSeed Require SeedAllocation.
From ManuscriptRoundPropagation Require Actions.
From ManuscriptOpenRounds Require OpenBase OpenRun.
From ManuscriptRoundTerminal Require Readback.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation rn:=rename_term.
Definition setup i:=Add i RoundSlot.rate.
Lemma last_at G i c:
 derives G(Eq(Add(setup i)(Mul RoundSlot.rate(Succ c)))(Add i(Mul RoundSlot.rate(Succ(Succ c))))).
Proof.
 eapply transitivity;[apply ArithmeticAdditionAssociativity.associative|].
 apply addition_right;eapply transitivity;[apply ArithmeticAdditionOrder.commutative|apply symmetry,arithmetic,multiplication_successor].
Qed.

Theorem after_seed (preserve:Actions.preserve_positive)(lower:Actions.lower_peak)
 G ht M b T i z cert s h c
 (sg:derives G(ArithmeticTowerSyntax.segment ht M b T))
 (span:derives G(Le(Add i(Mul RoundSlot.rate(Succ(Succ c))))ht))
 (old:derives G(digit T b i z))(seed:derives G(OpenState.packet(OpenState.budget z)cert s h c)):
 derives G Bot.
Proof.
 pose(last:=left_equality _ _ _ _ (symmetry _ _ _ (last_at G i c)) span).
 pose(fits:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G(setup i)(Mul RoundSlot.rate(Succ c)))last).
 eapply(ArithmeticSourceModelWitnesses.with_digit G ht M b T(setup i));[exact sg|exact fits|].
 intros J f pv move bound selected.
 pose proof(move _ sg)as segment;rewrite ArithmeticTowerRowSyntax.segment_rename in segment.
 pose proof(move _ old)as pre;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in pre.
 pose proof(move _ seed)as entry;rewrite OpenState.packet_ren,Entry.budget_ren in entry.
 eapply Readback.exclude. eapply(OpenBase.from_open preserve lower _ _ _ _ _ _ _ _ pv (rn f cert)).
 - exact segment.
 - exact(move _ last).
 - exact selected.
 - apply reflexive.
 - exact(Slot.at_digit _ _ _ _ _ _ _ _ _ _ _ _ segment (move _ fits) pre selected entry).
Qed.

Theorem from_source (preserve:Actions.preserve_positive)(lower:Actions.lower_peak)
 G W R check c t len ht M b T start v z cert s h V0 H0 W0 R0 W1 R1 V1 D L K
 (frame:derives G(RankWindow.input W R check c t len ht M b T start v))
 (mark:derives G(digit T b(SourcePhases.open_base start len c)z))
 (source:derives G(SeedAllocation.source z W1 R1 V1 D L K cert s h c))
 (vw:derives G(Le V0 z))(ww:derives G(Le W0 z))
 (raw:derives G(ArithmeticCheckerFacts.model W0 R0(Succ W0)))
 (six:derives G(TypingProgram.model V0 R0(Succ W0)H0))(closed:derives G(ClosedProbe.closed V0 H0 cert s)):
 derives G Bot.
Proof.
 eapply(after_seed preserve lower);[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ frame)))|
 exact(SourcePhases.fits _ _ _ _ _ _ _ _ _ _ _ _ _ (Succ c) frame (reflexive _ _))|exact mark|].
 exact(Entry.at_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ source vw ww raw six closed).
Qed.
Print Assumptions after_seed.
Print Assumptions from_source.
