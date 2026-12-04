(** Charge an equality child at the start of a comparison slot. The
    source equality interpretation reads only the raw and height tables.
    Its local height horizon can be set to the witnessed child height. *)
From Stdlib Require Import List.
From ManuscriptGeneratedComparison Require SetupQuery CommonSlot PhysicalRead.
From ManuscriptHeightEquality Require Resources Endpoint.
From ManuscriptUntaggedEquality Require Occurrence OccurrenceRows PhysicalPremise PriorOccurrence SourceDigit.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptHeightSchedule Require ChildSlot.
From ManuscriptPassSize Require SourceSlots SourcePhases.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyEnvironment ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticAdditionCancellation
 ArithmeticAdditionOrder ArithmeticSourcePremiseInduction ArithmeticTypedSourceApplicationRules ArithmeticTowerRowSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Definition horizon (e:nat->term) h i := match i with 8=>h | _=>e i end.
Definition start (e:nat->term) r := SourcePhases.typing(Occurrence.position e(e 8))r.
Lemma start_ren e r f : rn f(start e r)=start(act f e)(rn f r).
Proof. unfold start,Occurrence.position;rewrite ChildSlot.slot_ren,PriorOccurrence.pos_ren;reflexivity. Qed.
Lemma within G e h r (strict:derives G(Le(Succ h)r)):derives G(Le(Occurrence.position e h)(start e r)).
Proof.
 eapply transitive;[exact(SourceDigit.monotone G(e 15)(e 10) _ _ strict)|].
 apply ArithmeticAdditionOrder.left_monotone,ArithmeticAdditionCancellation.extend_right.
Qed.
Lemma resources G e h (fixed:derives G(Resources.data e))(fits:derives G(Le(Occurrence.position e h)(e 11))):
 derives G(Resources.data(horizon e h)).
Proof.
 apply and_intro;[exact(Resources.original _ _ fixed)|].
 apply and_intro;[exact(Resources.depth _ _ fixed)|].
 apply and_intro;[exact(Resources.tower _ _ fixed)|].
 exact(and_intro _ _ _ fits(Resources.fixed _ _ fixed)).
Qed.
Theorem at_height G e tags p h d D x y A n r z
 (env:derives G(Resources.data e))(row:derives G(ArithmeticSourcePremiseInduction.source e p(ej d D x y A)))
 (height:derives G(Depth.tree(e 18)(e 19)p h))(strict:derives G(Le(Succ h)r))
 (num:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))(inside:derives G(Le(start e r)(e 11)))
 (current:derives G(CommonSlot.mark(SetupQuery.query e tags) r z)):
 derives G(OccurrenceRows.packet e z n x y).
Proof.
 pose(order:=within G e h r strict).
 pose(F:=resources G e h env(transitive _ _ _ _ order inside)).
 eapply(Endpoint.at_height G (horizon e h) p h d D x y A n _ F row height(reflexive _ _)num).
 intros J f v m _ selected edge;rewrite PhysicalPremise.packet_ren.
 pose proof(m _ env)as E;rewrite Resources.data_ren in E.
 pose proof(m _ inside)as fits;cbn[rename_formula]in fits;rewrite start_ren in fits.
 pose proof(m _ order)as advance;cbn[rename_formula]in advance;rewrite start_ren in advance;
 unfold Occurrence.position in advance;rewrite PriorOccurrence.pos_ren in advance.
 pose proof(m _ current)as target;rewrite PhysicalRead.mark_ren in target.
 change (derives J(ArithmeticBoundedDigits.digitF(rn f(e 14))(rn f(e 13))
   (SourcePhases.typing(rn f(Occurrence.position e(e 8)))(rn f r))(rn f z))) in target.
 unfold Occurrence.position in target;rewrite PriorOccurrence.pos_ren in target.
 eapply PriorOccurrence.widen;[exact edge|].
 eapply(ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _ (Resources.tower _ _ E)advance fits selected target).
Qed.
Theorem from_child G e tags p h d D x y A n r z
 (env:derives G(Resources.data e))(row:derives G(ArithmeticSourcePremiseInduction.source e p(ej d D x y A)))
 (child:derives G(DepthView.below(e 18)(e 19)p h))(budget:derives G(Le h r))
 (num:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))(inside:derives G(Le(start e r)(e 11)))
 (current:derives G(CommonSlot.mark(SetupQuery.query e tags) r z)):
 derives G(OccurrenceRows.packet e z n x y).
Proof.
 eapply(PhysicalRead.enter G true _ _ _ _ _ child);intros J f k m lt ht.
 rewrite PhysicalPremise.packet_ren.
 pose proof(m _ env)as E;rewrite Resources.data_ren in E.
 pose proof(m _ row)as tree;rewrite ArithmeticSourcePremiseInduction.source_rename,ArithmeticTypedSourceApplicationRules.ej_rename in tree.
 pose proof(m _ num)as N;rewrite fact_rename in N.
 pose proof(m _ inside)as I;cbn[rename_formula]in I;rewrite start_ren in I.
 pose proof(m _ current)as S0;unfold CommonSlot.mark in S0;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in S0.
 change(CommonSlot.start(SetupQuery.query e tags)r)with(start e r)in S0;rewrite start_ren in S0.
 eapply(at_height J (act f e)(rn f tags) _ k);[exact E|exact tree|exact ht|exact(transitive _ _ _ _ lt(m _ budget))|exact N|exact I|exact S0].
Qed.
Print Assumptions at_height.
Print Assumptions from_child.
