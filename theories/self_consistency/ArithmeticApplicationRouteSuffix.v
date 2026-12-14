(** Once a root beta has been witnessed, extend its suffix with any actual
    action while keeping the original contraction and exact word factorization. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Compare_dec Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRoutes ArithmeticOccurrenceWordSuffix ArithmeticApplicationRouteSplitSyntax ArithmeticApplicationRouteSplitSetup ArithmeticLiftedPassProgram ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticApplicationRouteSuffix.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticApplicationRouteSplitSyntax.ArithmeticApplicationRouteSplitSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live.
Local Abbreviation seed:=ArithmeticApplicationRouteSplitSetup.seed.
Local Abbreviation matches:=ArithmeticOccurrenceWordSuffix.matches.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation append:=ArithmeticOccurrenceRoutes.append.
Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation pass:=ArithmeticLiftedPassProgram.fact.
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let x:=constr:(and_right _ _ _ A) in get x].
Definition update (s:fs) d w (i:nat):=match i with 20=>d|21=>w|_=>s i end.
Definition pack_suffix G p d w n u a s len word (B:forall i,i<20->derives G (Le(s i)(p 0)))(P:derives G (prefix p s))(E:derives G (matches (width(p 12))(Succ(s 18))(s 19) len word d w))(L:derives G (Le len d))(T:derives G (live p (p 12) len word (s 0)(s 12)(s 13)n u a)):derives G (output p d w n u a).
Proof.
 eapply (pack G true p d w n u a (update s len word));[|apply and_intro;[exact P|apply and_intro;[exact E|apply and_intro;[exact L|exact T]]]].
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ T))) as row;intros i h;change (i<22) in h.
 destruct (lt_dec i 20) as [sm|bg].
 - replace (update s len word i) with (s i);[apply B;exact sm|unfold update;do 20 (destruct i as [|i];[reflexivity|]);lia].
 - destruct (Nat.eq_dec i 20) as [->|h0];[|assert (i=21) as -> by lia];apply reflects;first [exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 1 row)|exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 2 row)].
Defined.
Definition step G p d w n u a s u' a' (M:derives G (seed p))(H:derives G (Le (Succ d)(p 13)))(B:forall i,i<ar true->derives G (Le(s i)(p 0)))(O:derives G (fallen p d w n u a s))(F:derives G (pass (p 6)(p 7)n u a u' a')):derives G (output p (Succ d) w n u' a').
Proof.
 assert (T:derives G (Le (Succ(s 20))(Succ d))) by (apply ArithmeticSuccessorDeductions.successor_monotone;get O).
 eapply (pack_suffix G p (Succ d) w n u' a' s (Succ(s 20))(s 21));[intros i L;apply B;cbn;lia|get O|apply ArithmeticOccurrenceWordSuffix.pass;get O|exact T|eapply (ArithmeticOccurrenceRouteLive.sweep _ _ _ (p 13));[get M|eapply transitive;[exact T|exact H]|get O|exact F]].
Defined.
Definition copy G p d w n u a s k x e u' a' (M:derives G (seed p))(H:derives G (Le (Succ d)(p 13)))(B:forall i,i<ar true->derives G (Le(s i)(p 0)))(O:derives G (fallen p d w (Succ n) u a s))(F:derives G (moves (box p) k x e u a u' a')):derives G (output p (Succ d)(append(width(p 12))d w k x e)n u' a').
Proof.
 assert (T:derives G (Le (Succ(s 20))(Succ d))) by (apply ArithmeticSuccessorDeductions.successor_monotone;get O).
 eapply (pack_suffix G p (Succ d) _ n u' a' s (Succ(s 20))(append(width(p 12))(s 20)(s 21) k x e));[intros i L;apply B;cbn;lia|get O|apply ArithmeticOccurrenceWordSuffix.copy;get O|exact T|eapply (ArithmeticOccurrenceRouteLive.copy _ _ _ (p 13));[get M|eapply transitive;[exact T|exact H]|get O|exact F]].
Defined.
End ArithmeticApplicationRouteSuffix.
Print Assumptions ArithmeticApplicationRouteSuffix.copy.
