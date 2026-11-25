(** The destination models on the literal rule suffice for the complete
    readback square, including the comparison of raw substitution orders. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticSourceModelWitnesses
 ArithmeticNeutralInterchangeSquare ArithmeticNeutralSquarePrice ArithmeticNeutralSquarePackages ArithmeticNeutralCommonSubstitutions ArithmeticNeutralReadbackChildren
 ArithmeticSourceBetaLeafCases ArithmeticProjectedSourceReserve ArithmeticSourceBetaCommonRoom ArithmeticSourceLocations ArithmeticProjectedRawInput ArithmeticConstructedStandardReadbackSyntax.
Module ArithmeticNeutralCompletedSquare.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation act:=ArithmeticNeutralSquarePackages.act.
Local Abbreviation it:=iterate.
Local Abbreviation pay:=ArithmeticNeutralSquarePrice.paid.
Local Abbreviation pkg:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation row:=ArithmeticNeutralCommonSubstitutions.row.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation bounds:=ArithmeticNeutralCommonSubstitutions.bounds.
Local Abbreviation result:=ArithmeticNeutralSquarePackages.result.
Local Abbreviation dest:=ArithmeticNeutralInterchangeSquare.destination.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Opaque iterate.
Definition parts (p:nat->term):=And (pkg (p 0)(Succ(p 9))(p 10)(p 11))(And (pkg (p 1)(p 9)(p 12)(p 13))(pkg (p 2)(p 9)(p 14)(p 15))).
Lemma parts_ren p f:rename_formula f (parts p)=parts (act f p).
Proof. unfold parts;cbn [rename_formula];rewrite !ArithmeticConstructedStandardReadbackSyntax.package_rename;reflexivity. Qed.
Definition costs v (p:nat->term):=And (pay (p 0)(it 1100 v))(And (pay (p 1)(it 1100 v))(pay (p 2)(it 1100 v))).
Definition widen G y v (H:derives G (pay y (it 1100 v))):derives G (pay y (it 1150 v)).
Proof. apply and_intro;[eapply transitive;[eapply and_left;exact H|apply height_monotone;lia]|eapply transitive;[eapply and_right;exact H|apply height_monotone;lia]]. Defined.
Definition pay_square G p v (M:derives G (model (p 5)(p 6)(Succ(p 5)))) (N:derives G (ArithmeticNormalizedFacts.model (p 7)(p 6)(Succ(p 5))(p 8)(Succ(p 7))))
 (W:derives G (And (Le (it 3413 v)(p 5))(Le (it 3413 v)(p 7))))(P:derives G (costs v p)):derives G (dest p (it 256 v)).
Proof.
 pose proof (ArithmeticNeutralSquarePrice.source_reserve G p (it 256 v) v (reflexive _ _) (widen _ _ _ (and_left _ _ _ P))(widen _ _ _ (and_left _ _ _ (and_right _ _ _ P)))(widen _ _ _ (and_right _ _ _ (and_right _ _ _ P)))) as cap.
 apply and_intro;[exact M|apply and_intro;[exact N|apply and_intro;[eapply transitive;[exact cap|eapply and_left;exact W]|eapply transitive;[exact cap|eapply and_right;exact W]]]].
Qed.
Theorem receipt G p v t a x y s (S:sc G (Succ(Succ(p 9))) t)(A:sc G (Succ(p 9)) a)(X:sc G (p 9) x)(B:derives G (bounds p v t a x))
 (i:row G v Substitute [Zero;a;t;s])(j:row G v Substitute [Zero;x;s;p 14])(l:row G v Shift [Zero;x;y])
 (h:row G v Substitute [Succ Zero;y;t;p 10])(k:row G v Substitute [Zero;x;a;p 12])
 (M:derives G (dest p (it 256 v)))(C:derives G (parts p)):derives G (result p).
Proof.
 eapply (ArithmeticNeutralCommonSubstitutions.observe G p v t a x y s);[exact S|exact A|exact X|exact B|exact i|exact j|exact l|exact h|exact k|].
 intros J f R m rows;rewrite ArithmeticNeutralSquarePackages.result_ren.
 pose proof (m _ M) as dd;rewrite ArithmeticNeutralInterchangeSquare.destination_ren,iterate_rename in dd;pose proof (m _ C) as cc;rewrite parts_ren in cc.
 eapply (ArithmeticNeutralInterchangeSquare.square J (act f p)(it 256 (rn f v)) R (rn f t)(rn f a)(rn f x)(rn f y)(rn f s));[exact rows|exact dd|eapply and_left;exact cc|eapply and_left;eapply and_right;exact cc|do 2 eapply and_right;exact cc].
Qed.
Definition table Q (p:nat->term) i:=match i with 5=>syntax_bound Q|6=>syntax_table Q|7=>normal_bound Q|8=>normal_table Q|_=>p i end.
Theorem literal_budget G e a b c r d i k w p wa wc wt wx v q j h u z f (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(C:derives G (costs v f)):derives G (dest (table (at_model b) f)(it 256 v)).
Proof.
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as room;destruct room as [M Q inc ps pn bs bn nn dd].
 eapply pay_square;[exact (original_model _ _ Q)|exact (normal_model _ _ Q)|exact (ArithmeticProjectedSourceReserve.beta 3413 ltac:(lia) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O)|exact C].
Qed.
End ArithmeticNeutralCompletedSquare.
Print Assumptions ArithmeticNeutralCompletedSquare.receipt.
Print Assumptions ArithmeticNeutralCompletedSquare.literal_budget.
