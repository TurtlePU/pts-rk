(** A nested original subterm may expose an inferred classifier larger
    than that subterm. Start its fresh substitution at the same fixed row
    432; every such history needs at most 48 additional tower rows above
    the original final sweep digit, independently of its binder depth. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticProductComparison ArithmeticSourceLocations ArithmeticSourceBinderTrip ArithmeticSourceStageConstruction ArithmeticSourceModelWitnesses
 ArithmeticSourceBetaLeafCases ArithmeticParallelRoundResources ArithmeticTowerFixedIteration ArithmeticBoundedDigits ArithmeticTermTowerBounds ArithmeticProjectedSourceReserve
 ArithmeticTypedSourceLocalSweeps ArithmeticTypedSourceSuperStripBudget ArithmeticTypedSourceParallelFunding ArithmeticHereditaryNormalSetup ArithmeticSourceBinderLayout.
Module ArithmeticProjectedSweepWindow.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation adv:=ArithmeticTowerFixedIteration.advance.
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation final:=ArithmeticTypedSourceLocalSweeps.final.
Local Abbreviation win:=ArithmeticTypedSourceParallelFunding.window.
Local Abbreviation row:=ArithmeticBoundedDigits.digitF.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Definition end_at mid r:=adv 48 (final mid r).
Definition start_at mid:=adv 432 (index mid).
Definition source mid:=it 256 (digit mid).
Definition start_value mid:=it 432 (digit mid).
Definition end_value v:=it 48 v.
Record paid G e mid r v:=Paid {
 supplied_tower:derives G (supplied e);
 end_room:derives G (Le (end_at mid r)(e 3));
 start_digit:derives G (row (e 6)(e 5)(start_at mid)(start_value mid));
 end_digit:derives G (row (e 6)(e 5)(end_at mid r)(end_value v));
 rounds:derives G (Le (last (start_at mid) r)(end_at mid r));
 source_bound:derives G (Le (normal_bound (at_model mid))(source mid))}.
Theorem charge G mid r:derives G (Le (last (start_at mid) r)(end_at mid r)).
Proof.
 unfold end_at,final;eapply right_equality;[apply ArithmeticEquality.symmetry,ArithmeticTypedSourceSuperStripBudget.commute|].
 unfold last;apply ArithmeticAdditionOrder.right_monotone,ArithmeticProductComparison.monotone;[apply reflexive|apply successor_right,reflexive].
Qed.
Theorem build G e mid stop r v (SG:derives G (supplied e)) (F:derives G (ArithmeticSourceStageConstruction.funded e mid)) (O:derives G (ends e stop))
 (W:derives G (win e mid stop 1178 (Succ r))) (D:derives G (row (e 6)(e 5)(final mid r) v)):paid G e mid r v.
Proof.
 pose proof (charge G mid r) as rr.
 assert (end0:derives G (Le (end_at mid r)(e 3))) by
 (eapply transitive;[exact (ArithmeticProjectedSourceReserve.room 48 1178 ltac:(lia) G e mid stop r W)|do 2 eapply and_left;exact O]).
 constructor;[exact SG|exact end0| | |exact rr|].
 - eapply ArithmeticParallelRoundResources.jump;[exact SG|eapply transitive;[|exact end0];eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact rr]|eapply and_left;eapply and_right;do 2 eapply and_left;exact F].
 - eapply ArithmeticParallelRoundResources.jump;[exact SG|exact end0|exact D].
 - eapply and_right;eapply ArithmeticSourceModelWitnesses.carriers;do 2 eapply and_right;exact F.
Qed.
Theorem beta G e a b c r d i k w p wa wc wt wx v q j h u z (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z):paid G e w (p 12) v.
Proof. destruct O as [[tr orig bg rr da dc dt dx] gr D F H K];eapply (build G e w b);[exact (ArithmeticSourceBinderTrip.segment tr)|exact (ArithmeticSourceBinderTrip.body_paid tr)|exact (ArithmeticSourceBinderTrip.last tr)|exact (ArithmeticTypedSourceParallelFunding.beta G 1178 ltac:(lia) e a b c r d i k w p tr orig bg)|exact D]. Qed.
Theorem raw_size G mid n y (N:derives G (Le n (source mid))) (Y:derives G (Le y (it 153 (it 21 (source mid))))):derives G (Le (Add n y)(start_value mid)).
Proof. apply (ArithmeticTermTowerBounds.sum_bound G n y (it 174 (source mid)));[eapply transitive;[exact N|apply ArithmeticTermTowerBounds.increasing]|exact Y]. Qed.
End ArithmeticProjectedSweepWindow.
Print Assumptions ArithmeticProjectedSweepWindow.beta.
Print Assumptions ArithmeticProjectedSweepWindow.raw_size.
