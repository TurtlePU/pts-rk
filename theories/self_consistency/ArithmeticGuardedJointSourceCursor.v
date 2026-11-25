(** Extract the joint-history allowance from the two actual child digits
    of an original source application. The time coordinate stays tied to
    the original reverse index selected by the firing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSourceLocations ArithmeticNormalHistorySyntax ArithmeticBoundedDigits ArithmeticProjectedSweepWindow ArithmeticProjectedNormalSweeps
 ArithmeticParallelRoundResources ArithmeticTowerFixedIteration ArithmeticProjectedRawInput ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticScopedApplicationCases ArithmeticCapturedSourceScopes ArithmeticNeutralApplicationResiduals ArithmeticGuardedJointRawStart
 ArithmeticGuardedJointCursor ArithmeticGuardedJointCursorDigits.
Module ArithmeticGuardedJointSourceCursor.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid. Local Abbreviation start:=ArithmeticProjectedSweepWindow.start_at. Local Abbreviation val:=ArithmeticProjectedSweepWindow.start_value.
Local Abbreviation last:=ArithmeticParallelRoundResources.last. Local Abbreviation adv:=ArithmeticTowerFixedIteration.advance. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation row:=ArithmeticNeutralApplicationResiduals.row. Local Abbreviation cursor:=ArithmeticGuardedJointCursor.cursor.
Local Abbreviation inputs:=ArithmeticScopedApplicationCases.inputs.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Theorem at_digit G e mid v W R p q s b0 L a0 K k b a
 (P:paid G e mid (s 5) v)(room:derives G (Le (last (adv 155 (start mid))(s 5))(e 3)))(T:derives G (inputs mid v W R p q s))
 (B:derives G (row q (s 0)(s 3)(s 1)(s 5)(s 7)b0 L))(A:derives G (row q (s 0)(s 4)(s 1)(s 5)(s 8)a0 K))
 (idx:derives G (Le k(s 5)))(bd:derives G (digit L (Succ(q 0))k b))(ad:derives G (digit K (Succ(q 0))k a)):
 derives G (cursor (e 3)(e 4)(e 5)(e 6)(s 0)k b a).
Proof.
 pose (z:=fun i=>nth i [e 3;e 4;e 5;e 6;start mid;val mid;s 0;s 5;b0;s 7;L;a0;s 8;K;k;b;a] Zero).
 pose (budget:=ArithmeticProjectedSweepWindow.source_bound _ _ _ _ _ P).
 eapply (ArithmeticGuardedJointCursorDigits.select G q q z).
 - unfold ArithmeticGuardedJointCursorDigits.rows,z;cbn [nth];repeat first [field T|exact (ArithmeticProjectedSweepWindow.supplied_tower _ _ _ _ _ P)|
 exact room|exact (ArithmeticProjectedSweepWindow.start_digit _ _ _ _ _ P)|exact idx|exact bd|exact ad|exact (and_right _ _ _ B)|exact (and_right _ _ _ A)|
 apply and_intro].
   + eapply (ArithmeticGuardedJointRawStart.actual G mid q (s 0)(s 1)(s 3)(s 5)(s 7)b0 L);first [field T|exact B|exact budget].
   + eapply (ArithmeticGuardedJointRawStart.actual G mid q (s 0)(s 1)(s 4)(s 5)(s 8)a0 K);first [field T|exact A|exact budget].
 - exists W,R;split;[field T|]. eapply (ArithmeticCapturedSourceScopes.in_table G e mid (s 5) v q (s 0)(s 1)(s 3)b0(s 7)L(s 5)b0 W R P);
 first [field T|exact B|apply reflexive|exact (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ (and_right _ _ _ B))].
 - exists W,R;split;[field T|]. eapply (ArithmeticCapturedSourceScopes.in_table G e mid (s 5) v q (s 0)(s 1)(s 4)a0(s 8)K(s 5)a0 W R P);
 first [field T|exact A|apply reflexive|exact (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ (and_right _ _ _ A))].
Qed.
End ArithmeticGuardedJointSourceCursor.
Print Assumptions ArithmeticGuardedJointSourceCursor.at_digit.
