(** Every strict child comparison can be read at the same digit, at the
    beginning of the parent's slot. This also works at rank zero. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From ManuscriptSourceStageTyping Require ComparisonQuery.
From ManuscriptHeightComparison Require DepthQuery History.
From ManuscriptHeightSchedule Require ChildSlot.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptPassSize Require SourcePhases PhaseDigit.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptUntaggedEquality Require StagePacket PriorOccurrence.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticTowerSyntax ArithmeticTowerRowSyntax
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticWorkerBodyEnvironment ArithmeticSuccessorDeductions
 ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation digit := ArithmeticBoundedDigits.digitF.
Local Abbreviation slot := SourcePhases.typing.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Definition start (e:nat->term) r := slot (e 4) r.
Definition mark (e:nat->term) r z := digit (e 5) (e 6) (start e r) z.

Theorem open_slot G e height r parent Z
 (sg:derives G(ArithmeticTowerSyntax.segment height (e 7)(e 6)(e 5)))
 (last:derives G(Le(ComparisonQuery.pos(e 4)r)height))
 (dst:derives G(mark e (Succ r) parent))
 (use:forall J f z, mv G J f ->
   derives J(mark(act f e)(rn f r)z) ->
   derives J(Le(start(act f e)(rn f r))(rn f height)) ->
   derives J(Le(it 16384 z)(rn f parent)) -> derives J(rename_formula f Z)):derives G Z.
Proof.
 assert(fits:derives G(Le(start e r)height)).
 { eapply transitive;[apply PhaseDigit.ordered,successor_right,reflexive|exact last]. }
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ _ _ sg fits).
 intros J f z m _ selected.
 unfold start in selected;rewrite ChildSlot.slot_ren in selected.
 pose proof(m _ dst)as pd;unfold mark,start in pd;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,ChildSlot.slot_ren in pd.
 pose proof(m _ sg)as tower;rewrite ArithmeticTowerRowSyntax.segment_rename in tower.
 change(derives G(Le(slot(e 4)(Succ r))height))in last.
 pose proof(m _ last)as endbound;cbn[rename_formula]in endbound;rewrite ChildSlot.slot_ren in endbound.
 pose proof(m _ fits)as first;cbn[rename_formula]in first;unfold start in first;rewrite ChildSlot.slot_ren in first.
 apply(use J f z m selected first).
 exact(PhaseDigit.reserve _ _ _ _ _ _ _ _ _ _ 16384 ltac:(vm_compute;lia) tower (reflexive _ _) endbound selected pd).
Qed.

Theorem read G e V H height r z h k p q d C s T U n x l y b
 (sg:derives G(ArithmeticTowerSyntax.segment height (e 7)(e 6)(e 5)))
 (last:derives G(Le(start e r)height))(at_start:derives G(mark e r z))
 (prior:derives G(History.prior e V H r))(strict:derives G(Le(Succ(Add h k))r))
 (hp:derives G(Depth.tree V H p h))(hq:derives G(Depth.tree V H q k))
 (left:derives G(fact(e 1)(Succ(e 0))Tree[p;tj d C s T]))
 (right:derives G(fact(e 1)(Succ(e 0))Tree[q;tj d C s U]))
 (num:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (lhs:derives G(SubjectTags.row(Storage.ceiling(e 0))(e 2)p x l))
 (rhs:derives G(SubjectTags.row(Storage.ceiling(e 0))(e 2)q y b)):
 derives G(ComparisonQuery.output(ComparisonQuery.sites e)z n T U x y).
Proof.
 pose(rank:=Add h k).
 pose(level:=History.earlier _ _ _ _ _ _ prior strict).
 pose(order:=PhaseDigit.ordered G (e 4) (Succ rank) r strict).
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ _ _ sg (transitive _ _ _ _ order last)).
 intros J f v m paid selected.
 pose proof(m _ level)as all;rewrite History.level_ren in all.
 pose proof(m _ hp)as H1;pose proof(m _ hq)as H2;unfold Depth.tree in H1,H2;rewrite DepthView.row_ren in H1,H2.
 pose proof(m _ left)as L;pose proof(m _ right)as R;pose proof(m _ num)as N;
 rewrite fact_rename in L,R,N;cbn[map]in L,R,N;rewrite ArithmeticTypedSourceTreeViews.tj_rename in L,R.
 pose proof(m _ lhs)as A;pose proof(m _ rhs)as B;unfold SubjectTags.row in A,B;
 rewrite fact_rename in A,B;cbn[map rn]in A,B;rewrite ?TagPackets.ceiling_ren in A,B.
 rewrite ChildSlot.slot_ren in selected.
 pose(out:=DepthQuery.read J (act f e) (rn f V)(rn f H)(rn f h)(rn f k) _ _ _ _ _ _ _ _ _ _ _ _ _
   all H1 H2 L R N A B paid selected).
 pose proof(m _ at_start)as dst;unfold mark,start in dst;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,ChildSlot.slot_ren in dst.
 pose proof(m _ sg)as tower;rewrite ArithmeticTowerRowSyntax.segment_rename in tower.
 pose proof(m _ last)as endbound;unfold start in endbound;cbn[rename_formula]in endbound;rewrite ChildSlot.slot_ren in endbound.
 pose proof(m _ order)as stages;cbn[rename_formula]in stages;rewrite !ChildSlot.slot_ren in stages.
 pose(widen:=ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _ tower stages endbound selected dst).
 unfold ComparisonQuery.output;cbn[rename_formula];rewrite StagePacket.packet_ren.
 exact(and_intro _ _ _ (and_left _ _ _ out)(PriorOccurrence.widen _ _ _ _ _ _ _ (and_right _ _ _ out)widen)).
Qed.
Print Assumptions open_slot.
Print Assumptions read.
