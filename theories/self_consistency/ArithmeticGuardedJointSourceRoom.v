(** The original rule's 1178-row window already covers the 155 extra
    rows for joint substitution at the selected cursor of either child. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticSourceLocations ArithmeticSourceBinderTrip ArithmeticSourceBinderLayout ArithmeticSourceBetaLeafCases
 ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceLocalSweeps ArithmeticProjectedSourceReserve ArithmeticProjectedSweepWindow ArithmeticTypedSourceSuperStripBudget
 ArithmeticParallelRoundResources ArithmeticTowerFixedIteration.
Module ArithmeticGuardedJointSourceRoom.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation last:=ArithmeticParallelRoundResources.last. Local Abbreviation adv:=ArithmeticTowerFixedIteration.advance.
Local Abbreviation win:=ArithmeticTypedSourceParallelFunding.window. Local Abbreviation start:=ArithmeticProjectedSweepWindow.start_at.
Local Abbreviation final:=ArithmeticTypedSourceLocalSweeps.final.
Definition charge G mid r:derives G (Le (last (adv 155 (start mid)) r)(adv 203 (final mid r))).
Proof.
 unfold start,final;eapply right_equality;[apply symmetry,ArithmeticTypedSourceSuperStripBudget.commute|].
 rewrite !ArithmeticProjectedSourceReserve.compose;unfold last;apply ArithmeticAdditionOrder.right_monotone,ArithmeticProductComparison.monotone;
 [apply reflexive|apply successor_right,reflexive].
Qed.
Definition room G e mid stop r (W:derives G (win e mid stop 1178 (Succ r)))(E:derives G (ends e stop)):
 derives G (Le (last (adv 155 (start mid))r)(e 3)).
Proof. eapply transitive;[apply charge|eapply transitive;[exact (ArithmeticProjectedSourceReserve.room 203 1178 ltac:(lia) G e mid stop r W)|do 2 eapply and_left;exact E]]. Qed.
Theorem beta G e a b c rank depth src dest w p wa wc wt wx v q j h u z
 (O:ArithmeticSourceBetaLeafCases.observations G e a b c rank depth src dest w p wa wc wt wx v q j h u z):
 derives G (Le (last (adv 155 (start w))(p 12))(e 3)).
Proof. destruct O as [[tr orig bg rr da dc dt dx] gr D F H K];exact (room G e w b (p 12)
 (ArithmeticTypedSourceParallelFunding.beta G 1178 ltac:(lia) e a b c rank depth src dest w p tr orig bg)(ArithmeticSourceBinderTrip.last tr)). Qed.
End ArithmeticGuardedJointSourceRoom.
Print Assumptions ArithmeticGuardedJointSourceRoom.beta.
