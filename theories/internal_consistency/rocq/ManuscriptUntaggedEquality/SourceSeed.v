(** Pay for the fixed endpoint models from the first source slot of the
    original tower. Their codes are available to every equality rule. *)
From Stdlib Require Import Lia.
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require SourceBase SourceAmbient SourceDigit PriorOccurrence Midpoint ProductSites.
From ManuscriptPassSize Require SourceSlots RankWindow.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTowerFixedIteration ArithmeticSourceWindowBudget
 ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticBoundedDigitSubstitution
 ArithmeticBoundedDigits ArithmeticSourceModelWitnesses ArithmeticDomainSyntax.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation adv := ArithmeticTowerFixedIteration.advance.
Local Abbreviation pos := SourceSlots.source.

Lemma origin G i l : derives G (Le i (pos i l Zero)).
Proof. eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticAdditionCancellation.extend_right]. Qed.
Lemma advance_monotone k G i j (order : derives G (Le i j)) : derives G (Le (adv k i) (adv k j)).
Proof. induction k;[exact order|apply ArithmeticSuccessorDeductions.successor_monotone, IHk]. Qed.
Lemma price G e v (F : derives G (PriorOccurrence.frame e))
 (mark : derives G (ArithmeticBoundedDigits.digitF (e 14)(e 13)(position e Zero)v)) :
 derives G (Le (SourceBase.bound(e 0)) v).
Proof.
 pose (fields:=and_right _ _ _ (and_right _ _ _ F)).
 pose (sg:=and_left _ _ _ fields). pose (slot:=and_right _ _ _ fields).
 eapply transitive; [apply ArithmeticTermTowerBounds.monotone;exact (and_left _ _ _ (and_right _ _ _ slot))|].
 eapply ArithmeticSourceWindowBudget.repeated; [exact sg| | |exact (and_left _ _ _ slot)|exact mark].
 - eapply transitive; [exact (advance_monotone 1032 G _ _ (origin G (e 15)(e 10)))|].
   exact (SourceDigit.distance G (e 15)(e 10) Zero 1032 ltac:(vm_compute;lia)).
 - exact (PriorOccurrence.inside _ _ _ F (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero _ _))).
Qed.

Definition params (e:nat->term) Tag R H z i :=
 match i with 2=>Tag|3=>SourceBase.raw(e 0)|4=>R|5=>SourceBase.six(e 0)|6=>H|17=>z|_=>e i end.
Theorem allocate G e Z (F : derives G (PriorOccurrence.frame e))
 (use : forall J f Tag R H v, mv G J f -> derives J (SourceAmbient.data (params(act f e)Tag R H v)) ->
  derives J (rename_formula f Z)) : derives G Z.
Proof.
 pose (sg:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ F))).
 pose (last:=PriorOccurrence.inside _ _ _ F (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero _ _))).
 eapply (ArithmeticSourceModelWitnesses.with_digit G _ _ _ _ (position e Zero));[exact sg|exact last|].
 intros I f v m small mark. pose proof (m _ F) as fi;rewrite PriorOccurrence.frame_ren in fi.
 unfold position in mark;rewrite PriorOccurrence.pos_ren in mark.
 pose (bill:=price I (act f e) v fi mark).
 eapply (SourceBase.allocate I (rn f(e 0)));intros J g Tag R H u ready tc rc hc.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply (use J _ Tag R H (rn g v) (Supply.join _ _ _ _ _ m u)).
 pose proof (u _ fi) as fj;rewrite PriorOccurrence.frame_ren in fj.
 pose proof (u _ mark) as digit;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,PriorOccurrence.pos_ren in digit.
 pose proof (u _ bill) as budget; cbn [rename_formula] in budget;unfold SourceBase.bound in budget;rewrite ArithmeticTermTowerBounds.iterate_rename in budget.
 unfold SourceAmbient.data,SourceAmbient.initial,SourceAmbient.room,params,sites,position,act in *.
 rewrite <- (rename_term_comp (e 0) g f).
 apply and_intro;[unfold PriorOccurrence.frame in *;cbn beta iota;rewrite !rename_term_comp in fj;exact fj|].
 apply and_intro;[exact ready|]. apply and_intro;[rewrite !rename_term_comp in digit;exact digit|].
 pose (base:=rn g(rn f(e 0))).
 pose (wf:=ArithmeticTermTowerBounds.height_monotone 768 1024 ltac:(lia) J base).
 pose (paid:=transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 1024 1032 ltac:(lia) J base) budget).
 apply and_intro;[exact (transitive _ _ _ _ (SourceBase.fee J base) wf)|].
 exact (and_intro _ _ _ (SourceBase.fee J base) (and_intro _ _ _ paid (and_intro _ _ _ (transitive _ _ _ _ rc budget) (transitive _ _ _ _ wf paid)))).
Qed.
Print Assumptions allocate.
