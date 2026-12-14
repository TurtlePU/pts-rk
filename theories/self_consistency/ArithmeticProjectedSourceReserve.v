(** Additional fixed workspace above the very same final sweep digit. Both
    application rules and beta already pay for these rows in their guarded
    source rule; the two selected histories need no change. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder
 ArithmeticSourceLocations ArithmeticSourceBinderLayout ArithmeticSourceBinderTrip ArithmeticSourceModelWitnesses ArithmeticTypedSourceParallelFunding
 ArithmeticTypedSourceLocalSweeps ArithmeticTypedSourceSuperStripBudget ArithmeticParallelRoundResources ArithmeticTowerFixedIteration ArithmeticTermTowerBounds
 ArithmeticSourceWindowBudget ArithmeticBoundedDigits ArithmeticTypedModelSyntax ArithmeticHereditaryNormalSetup ArithmeticSourceBetaLeafCases.
Module ArithmeticProjectedSourceReserve.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation adv:=ArithmeticTowerFixedIteration.advance.
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation final:=ArithmeticTypedSourceLocalSweeps.final.
Local Abbreviation win:=ArithmeticTypedSourceParallelFunding.window.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Lemma compose k j x:adv k (adv j x)=adv (k+j) x.
Proof. induction k;simpl;congruence. Qed.
Definition room k offset (enough:384+k<=306+offset) G e mid stop r (W:derives G (win e mid stop offset (Succ r))):
 derives G (Le (adv k (final mid r))(index stop)).
Proof.
 apply (ArithmeticTypedSourceSuperStripBudget.margin k k (le_n k) G (adv 384 (index mid))(Succ r)(Succ r));[apply reflexive|].
 eapply transitive;[|eapply and_left;exact W].
 unfold last;apply ArithmeticAdditionOrder.left_monotone;rewrite !compose;apply ArithmeticSourceBinderLayout.increase;lia.
Qed.
Theorem price k offset (enough:384+k<=306+offset) G e mid stop r v (SG:derives G (supplied e)) (O:derives G (ends e stop))
 (W:derives G (win e mid stop offset (Succ r))) (D:derives G (ArithmeticBoundedDigits.digitF (e 6)(e 5)(final mid r) v)):
 derives G (Le (it k v)(seed stop)).
Proof.
 eapply transitive;[eapply (ArithmeticSourceWindowBudget.repeated k G (e 3)(e 4)(e 5)(e 6)(final mid r)(index stop));[exact SG|exact (room k offset enough _ _ _ _ _ W)|do 2 eapply and_left;exact O|exact D|eapply and_left;eapply and_right;eapply and_left;exact O]|eapply and_right;exact O].
Qed.
Theorem beta k (funded:384+k<=4096) G e a b c r d i j w p wa wc wt wx v q l h u z
 (O:obs G e a b c r d i j w p wa wc wt wx v q l h u z):
 derives G (And (Le (it k v)(syntax_bound (at_model b)))(Le (it k v)(normal_bound (at_model b)))).
Proof.
 destruct O as [[tr o bg rr da dc dt dx] gr L F H K].
 pose proof (ArithmeticTypedSourceParallelFunding.beta G (78+k) ltac:(lia) e a b c r d i j w p tr o bg) as win0.
 pose proof (price k (78+k) ltac:(lia) G e w b (p 12) v (ArithmeticSourceBinderTrip.segment tr)(ArithmeticSourceBinderTrip.last tr) win0 L) as pay.
 apply and_intro;eapply transitive;[exact pay|apply ArithmeticTypedModelSyntax.syntax_cover|exact pay|apply ArithmeticTypedModelSyntax.normal_cover].
Qed.
End ArithmeticProjectedSourceReserve.
Print Assumptions ArithmeticProjectedSourceReserve.price.
Print Assumptions ArithmeticProjectedSourceReserve.beta.
