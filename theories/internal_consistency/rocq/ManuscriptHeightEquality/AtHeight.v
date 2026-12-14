(** One signed rule consumes the previous tower digit and deposits its
    entire equality packet at the next one. The index is the branch height. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From ManuscriptHeightEquality Require Resources.
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require OccurrenceRows SourceDigit SourceAmbient PriorOccurrence
 StagePrices StagePacket PhysicalPremise.
From ManuscriptPassSize Require SourceSlots PhaseDigit.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticWorkerBodyEnvironment
 ArithmeticTowerRowSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticSuccessorDeductions ArithmeticSourceWindowBudget
 ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation pos:=SourceSlots.source.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition at_before (e:nat->term) h v:=digit(e 14)(e 13)(pos(e 15)(e 10)h)v.
Record slot G e h v:=Slot {
 resources:derives G(Resources.data e);
 rank_bound:derives G(Le h(e 8));
 paid:derives G(at_before e h v);
 raw_width:derives G(Le(e 3)v);
 raw_code:derives G(Le(e 4)v);
 six_width:derives G(Le(e 5)v)
}.
Lemma before_ren e h v f:rename_formula f(at_before e h v)=at_before(act f e)(rn f h)(rn f v).
Proof. unfold at_before;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,PriorOccurrence.pos_ren;reflexivity. Qed.
Lemma fits G e i (F:derives G(Resources.data e))(bound:derives G(Le i(Succ(e 8)))):
 derives G(Le(pos(e 15)(e 10)i)(e 11)).
Proof. exact(transitive _ _ _ _ (SourceDigit.monotone _ _ _ _ _ bound)(Resources.last _ _ F)). Qed.

Theorem open_stage G e h v Z (F:derives G(Resources.data e))(rank:derives G(Le h(e 8)))
 (positive:derives G(Le(Succ Zero)h))(end_digit:derives G(at_before e(Succ h)v))
 (use:forall J f z,mv G J f->slot J(act f e)(rn f h)z->
  derives J(Le(it StagePrices.storage z)(rn f v))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(sg:=Resources.tower _ _ F).
 pose(here_fits:=fits _ _ _ F(successor_right _ _ _ rank)).
 pose(last:=fits _ _ _ F(ArithmeticSuccessorDeductions.successor_monotone _ _ _ rank)).
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ (pos(e 15)(e 10)h)_ sg here_fits).
 intros J f z move _ selected. rewrite PriorOccurrence.pos_ren in selected.
 pose proof(move _ F)as env;rewrite Resources.data_ren in env.
 pose(s:=Resources.tower _ _ env).
 pose(edges:=and_right _ _ _ (Resources.fixed _ _ env)).
 pose(initial:=and_left _ _ _ edges).
 pose(bounds:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ edges))).
 pose(next:=SourceDigit.monotone J (rn f(e 15))(rn f(e 10)) _ _ (move _ positive)).
 pose proof(move _ here_fits)as ok;cbn[rename_formula]in ok;rewrite PriorOccurrence.pos_ren in ok.
 pose(seed:=ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _ s next ok initial selected).
 pose proof(move _ end_digit)as d;rewrite before_ren in d.
 pose proof(move _ last)as end_fits;cbn[rename_formula]in end_fits;rewrite PriorOccurrence.pos_ren in end_fits.
 apply(use _ f z move).
 - constructor;[exact env|exact(move _ rank)|exact selected| | |].
   + exact(transitive _ _ _ _ (and_left _ _ _ bounds)seed).
   + exact(transitive _ _ _ _ (and_left _ _ _ (and_right _ _ _ bounds))seed).
   + exact(transitive _ _ _ _ (and_right _ _ _ (and_right _ _ _ bounds))seed).
 - eapply ArithmeticSourceWindowBudget.repeated;[exact s| |exact end_fits|exact selected|exact d].
   apply SourceDigit.distance;vm_compute;lia.
Qed.
Print Assumptions open_stage.
