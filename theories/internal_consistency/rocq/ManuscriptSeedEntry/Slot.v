(** Fund the initial bank at a literal digit in the round tower. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticAdditionCancellation
 ArithmeticFiniteSetActions ArithmeticTowerFixedIteration ArithmeticTowerSyntax ArithmeticSourceWindowBudget
 ArithmeticBoundedDigits ArithmeticNumeralExponent.
From ManuscriptProbeTelescope Require ProbeSetup.
From ManuscriptPassRounds Require RoundSlot.
From ManuscriptSeedEntry Require Export Entry.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation cap t:=(ArithmeticFiniteSetActions.capacity(Succ t)).
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.

(** Every width and every new table in the construction uses one of the
    three widths z, middle z W or receiver z W. *)
Theorem storage G z W t (w:derives G(Le W z))
 (fit:derives G(Le t(ProbeSetup.receiver z W))):
 derives G(And(Le t(budget z))(Le(cap t)(budget z))).
Proof.
 pose(B:=reserve G z W w);apply and_intro.
 - eapply transitive;[exact fit|eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 8)|exact B]].
 - exact(transitive _ _ _ _ (ProbeSetup.capacity_room G z W t fit) B).
Qed.
Theorem widths G z W:derives G(And(Le z(ProbeSetup.middle z W))
 (Le(ProbeSetup.middle z W)(ProbeSetup.receiver z W))).
Proof. apply and_intro;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|]|];apply ArithmeticTermTowerBounds.increasing. Qed.

Lemma enlarge G b v c s h c0 (le:derives G(Le b v))(P:derives G(packet b c s h c0)):
 derives G(packet v c s h c0).
Proof.
 eapply(use _ _ _ _ _ _ _ P);intros J f m a small S;rewrite packet_ren.
 eapply(pack _ _ a);[intros j t;exact(transitive _ _ _ _ (small j t)(m _ le))|exact S].
Qed.
Lemma distance G i:derives G(Le(ArithmeticTowerFixedIteration.advance 2048 i)(Add i RoundSlot.rate)).
Proof. eapply left_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|].
 eapply right_equality;[apply addition_right,symmetry,(ArithmeticNumeralExponent.power 11)|apply reflexive].
Qed.
Theorem at_digit G height M b T i z v c s h c0
 (segment:derives G(ArithmeticTowerSyntax.segment height M b T))(last:derives G(Le(Add i RoundSlot.rate)height))
 (start:derives G(digit T b i z))(next:derives G(digit T b(Add i RoundSlot.rate)v))
 (P:derives G(packet(budget z)c s h c0)):derives G(packet v c s h c0).
Proof.
 apply(enlarge _ (budget z));[|exact P].
 eapply transitive;[apply within_stage|exact(ArithmeticSourceWindowBudget.repeated 2048 _ _ _ _ _ _ _ _ _
 segment (distance G i) last start next)].
Qed.
Print Assumptions storage.
Print Assumptions widths.
Print Assumptions at_digit.
