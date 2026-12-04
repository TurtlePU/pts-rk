(** One source rule consumes the preceding digit and writes its result in
    the digit assigned to its physical proof code. *)
From Stdlib Require Import Lia.
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require SourceAmbient PhysicalPremise PriorOccurrence OccurrenceRows StagePrices SourceDigit.
From ManuscriptPassSize Require SourceSlots.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticBoundedDigits
 ArithmeticTowerRowSyntax ArithmeticSourceModelWitnesses ArithmeticWorkerBodyEnvironment ArithmeticBoundedDigitSubstitution
 ArithmeticDomainSyntax ArithmeticTermTowerBounds.
Import ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition before (e:nat->term) c v := digit (e 14)(e 13)(SourceSlots.source(e 15)(e 10)c)v.
Record input G e c v := Input {
 ambient : derives G (SourceAmbient.data e);
 at_root : derives G (Le c (e 8));
 at_digit : derives G (before e c v);
 raw_width : derives G (Le(e 3)v);
 raw_code : derives G (Le(e 4)v);
 six_width : derives G (Le(e 5)v)
}.

Lemma positive G j rule cs c (lit : derives G (Eq(pair_term j (pair_term rule cs)) c)) :
 derives G (Le (Succ Zero) c).
Proof.
 eapply right_equality; [exact lit|].
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone, zero|apply ArithmeticPairDeductions.left_bound].
Qed.

Theorem fund G e c n x y z (A : derives G (SourceAmbient.data e))
 (positive : derives G (Le (Succ Zero) c)) (root : derives G (Le c (e 8)))
 (mark : derives G (digit(e 14)(e 13)(position e c)z))
 (local : forall J f v, mv G J f -> input J (act f e) (rn f c) v ->
  derives J (OccurrenceRows.packet (act f e) (ArithmeticTermTowerBounds.iterate StagePrices.storage v)
    (rn f n)(rn f x)(rn f y))) : derives G (OccurrenceRows.packet e z n x y).
Proof.
 pose (F:=and_left _ _ _ A). pose (sg:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ F))).
 pose (limit:=PriorOccurrence.inside G e c F (successor_right _ _ _ root)).
 eapply ArithmeticSourceModelWitnesses.with_digit; [exact sg|exact limit|].
 intros J f v m paid selected. rewrite PhysicalPremise.packet_ren.
 pose proof (m _ A) as ctx; rewrite SourceAmbient.data_ren in ctx.
 pose proof (m _ mark) as last;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in last.
 unfold position in last;rewrite PriorOccurrence.pos_ren in last.
 rewrite PriorOccurrence.pos_ren in selected.
 pose (funded:=and_right _ _ _ (and_right _ _ _ ctx)).
 pose (first:=and_left _ _ _ funded). pose (room:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ funded))).
 pose (frame:=and_left _ _ _ ctx). pose (segment:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ frame))).
 pose (ord:=SourceDigit.monotone J (rn f(e 15))(rn f(e 10)) _ _ (m _ positive)).
 pose proof (m _ limit) as current;cbn [rename_formula] in current;rewrite PriorOccurrence.pos_ren in current.
 pose (below:=ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _ segment ord current first selected).
 pose (next:=ArithmeticSuccessorDeductions.successor_monotone _ _ _ (m _ root)).
 eapply PriorOccurrence.widen;[apply (local J f v m);constructor|].
 - exact ctx.
 - exact (m _ root).
 - exact selected.
 - exact (transitive _ _ _ _ (and_left _ _ _ room) below).
 - exact (transitive _ _ _ _ (and_left _ _ _ (and_right _ _ _ room)) below).
 - exact (transitive _ _ _ _ (and_right _ _ _ (and_right _ _ _ room)) below).
 - eapply SourceDigit.reserve; [abstract(vm_compute;lia)|exact frame|apply reflexive|exact next|exact selected|exact last].
Qed.
Print Assumptions fund.
