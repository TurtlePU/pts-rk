(** Read the child's signed equality at its chosen height and carry it
    into the receiver used by the parent. *)
From Stdlib Require Import List.
From ManuscriptHeightEquality Require Resources Measured AtHeight.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require PriorOccurrence PhysicalPremise OccurrenceRows StagePacket SourceDigit.
From ManuscriptPassSize Require SourceSlots.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticBoundedDigitSubstitution
 ArithmeticWorkerBodyEnvironment ArithmeticTowerRowSyntax ArithmeticTypedSourceApplicationRules
 ArithmeticCallBounds ArithmeticDomainSyntax ArithmeticFormulaSubstitution ArithmeticSourcePremiseInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.

Lemma measured_ren e p j f:rename_formula f(Measured.all_heights e p j)=
 Measured.all_heights(act f e)(rn f p)(rn f j).
Proof. rewrite <-!Measured.at_proof,ArithmeticSourcePremiseInduction.result_rename;reflexivity. Qed.

Lemma move_slot G J e h z f (m:mv G J f)(slot:AtHeight.slot G e h z):
 AtHeight.slot J(act f e)(rn f h)(rn f z).
Proof.
 destruct slot as [data cap digit w p v];constructor.
 - pose proof(m _ data)as d;rewrite Resources.data_ren in d;exact d.
 - exact(m _ cap).
 - pose proof(m _ digit)as d;rewrite AtHeight.before_ren in d;exact d.
 - exact(m _ w).
 - exact(m _ p).
 - exact(m _ v).
Qed.

Theorem at_child G e p k h d D x y A n z (parent:AtHeight.slot G e h z)
 (strict:derives G(Le(Succ k)h))(depth:derives G(Depth.tree(e 18)(e 19)p k))
 (tree:derives G(fact(e 1)(Succ(e 0))Tree[p;ej d D x y A]))
 (num:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (ih:derives G(Measured.all_heights e p(ej d D x y A))):derives G(OccurrenceRows.packet e z n x y).
Proof.
 destruct parent as [F rank mark rw rc sw].
 pose(sg:=Resources.tower _ _ F).
 pose(last:=AtHeight.fits _ _ _ F(successor_right _ _ _ rank)).
 pose(order:=SourceDigit.monotone G(e 15)(e 10)_ _ strict).
 pose(cap:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ strict)rank).
 eapply(ArithmeticSourceModelWitnesses.with_digit G(e 11)(e 12)(e 13)(e 14)(Occurrence.position e k)_ sg
   (transitive _ _ _ _ order last)).
 intros J f u move fits digit.
 rewrite PhysicalPremise.packet_ren.
 pose proof(move _ mark)as m;rewrite AtHeight.before_ren in m.
 pose proof(move _ sg)as s;rewrite ArithmeticTowerRowSyntax.segment_rename in s.
 pose proof(ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _ s (move _ order)(move _ last) digit m)as le.
 eapply PriorOccurrence.widen;[|exact le].
 pose proof(move _ ih)as i;rewrite measured_ren,ArithmeticTypedSourceApplicationRules.ej_rename in i.
 pose proof(move _ tree)as t;rewrite fact_rename in t;cbn[map]in t;rewrite ArithmeticTypedSourceApplicationRules.ej_rename in t.
 pose proof(move _ depth)as q;unfold Depth.tree in q;rewrite DepthView.row_ren in q.
 pose proof(move _ num)as a;rewrite fact_rename in a.
 unfold Occurrence.position in digit;rewrite PriorOccurrence.pos_ren in digit.
 exact(Measured.read J(act f e)(rn f p)(rn f k)_ _ _ _ _ _ u i q t a(move _ cap)fits digit).
Qed.
Theorem from_below G e p h d D x y A n z (parent:AtHeight.slot G e h z)
 (below:derives G(DepthView.below(e 18)(e 19)p h))
 (tree:derives G(fact(e 1)(Succ(e 0))Tree[p;ej d D x y A]))
 (num:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (ih:derives G(Measured.all_heights e p(ej d D x y A))):derives G(OccurrenceRows.packet e z n x y).
Proof.
 eapply ex_elim;[exact below|].
 match goal with |-derives (?B::?C) _=>
  assert(m:mv G (B::C) S)by(intros u v;apply under,renaming,v);
  pose(w:=and_right _ _ _ (here C B)) end.
 unfold shift_formula;rewrite PhysicalPremise.packet_ren.
 pose proof(m _ tree)as t;rewrite fact_rename in t;cbn[map]in t;rewrite ArithmeticTypedSourceApplicationRules.ej_rename in t.
 pose proof(m _ num)as a;rewrite fact_rename in a.
 pose proof(m _ ih)as i;rewrite measured_ren,ArithmeticTypedSourceApplicationRules.ej_rename in i.
 exact(at_child _ (act S e)(rn S p)(Var 0)(rn S h) _ _ _ _ _ (rn S n)(rn S z)
   (move_slot _ _ _ _ _ _ m parent)(and_left _ _ _ w)(and_right _ _ _ w)t a i).
Qed.
Print Assumptions at_child.
Print Assumptions from_below.
