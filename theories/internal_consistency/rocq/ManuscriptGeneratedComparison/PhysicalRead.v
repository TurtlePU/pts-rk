(** Compare at two physical occurrences. A conversion descends on one
    side and keeps the other tree. A principal rule descends on both. *)
From Stdlib Require Import List Lia.
From ManuscriptGeneratedComparison Require CommonSlot.
From ManuscriptHeightComparison Require History.
From ManuscriptSourceStageTyping Require ComparisonQuery.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptUntaggedEquality Require StagePacket.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticTreeCodes
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceTreeViews ArithmeticCallBounds
 ArithmeticAdditionOrder ArithmeticClauseRenaming ArithmeticInductionSyntax ArithmeticDomainSyntax.
From ManuscriptHeightSchedule Require ChildSlot.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Definition credit (down:bool) V H p h :=
 if down then DepthView.below V H p h else Depth.tree V H p h.
Definition step (down:bool)(k:term) := if down then Succ k else k.
Lemma credit_ren down V H p h f :
 rename_formula f(credit down V H p h)=credit down(rn f V)(rn f H)(rn f p)(rn f h).
Proof. destruct down;[apply DepthView.below_ren|apply DepthView.row_ren]. Qed.
Lemma physical_child G V H j key codeset i p h (nth:nth_error codeset i=Some p)
 (md:derives G(Depth.model V H))(tree:derives G(Depth.tree V H(pair_term j(pair_term key(codes codeset)))h)):
 derives G(credit true V H p h).
Proof. exact(DepthView.child _ _ _ _ _ _ _ nth md(DepthView.forest_of_node _ _ _ _ _ _ _ md tree)). Qed.
Lemma enter G down V H p h Z (given:derives G(credit down V H p h))
 (use:forall J f k,mv G J f -> derives J(Le(step down k)(rn f h)) ->
 derives J(Depth.tree(rn f V)(rn f H)(rn f p)k) -> derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct down.
 - eapply ex_elim;[exact given|].
   match goal with |-derives (?F::?C) _=>pose(D:=and_right _ _ _ (here C F)) end.
   apply(use _ S (Var 0));[intros A a;apply under,renaming,a|exact(and_left _ _ _ D)|exact(and_right _ _ _ D)].
 - rewrite <-(ArithmeticInductionSyntax.rename_identity Z).
   apply(use G (fun i=>i) h).
   + intros A a;rewrite ArithmeticInductionSyntax.rename_identity;exact a.
   + rewrite ArithmeticClauseRenaming.term_identity;apply reflexive.
   + rewrite !ArithmeticClauseRenaming.term_identity;exact given.
Qed.
Definition rows (e a:nat->term) :=
 And(fact(e 1)(Succ(e 0))Tree[a 0;tj(a 2)(a 3)(a 4)(a 5)])
 (And(fact(e 1)(Succ(e 0))Tree[a 1;tj(a 2)(a 3)(a 4)(a 6)])
 (And(fact(e 1)(Succ(e 0))Natural[a 2;a 7])
 (And(SubjectTags.row(Storage.ceiling(e 0))(e 2)(a 0)(a 8)(a 9))
 (SubjectTags.row(Storage.ceiling(e 0))(e 2)(a 1)(a 10)(a 11))))).
Definition output (e a:nat->term) z :=
 ComparisonQuery.output(ComparisonQuery.sites e)z(a 7)(a 5)(a 6)(a 8)(a 10).
Lemma rows_ren e a f : rename_formula f(rows e a)=rows(act f e)(act f a).
Proof. unfold rows,SubjectTags.row;cbn[rename_formula];rewrite !fact_rename;cbn[map rn];
 rewrite !ArithmeticTypedSourceTreeViews.tj_rename,!TagPackets.ceiling_ren;reflexivity. Qed.
Lemma output_ren e a z f : rename_formula f(output e a z)=output(act f e)(act f a)(rn f z).
Proof. unfold output,ComparisonQuery.output;cbn[rename_formula];rewrite StagePacket.packet_ren;reflexivity. Qed.
Lemma mark_ren e r z f:rename_formula f(CommonSlot.mark e r z)=CommonSlot.mark(act f e)(rn f r)(rn f z).
Proof. unfold CommonSlot.mark,CommonSlot.start;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,ChildSlot.slot_ren;reflexivity. Qed.

Lemma read_heights G e a V H height h k i j z dl dr (nontrivial:orb dl dr=true)
 (sg:derives G(ArithmeticTowerSyntax.segment height(e 7)(e 6)(e 5)))
 (fits:derives G(Le(CommonSlot.start e(Add h k))height))(digit:derives G(CommonSlot.mark e(Add h k)z))
 (ih:derives G(History.prior e V H(Add h k)))(source:derives G(rows e a))
 (left:derives G(Depth.tree V H(a 0)i))(right:derives G(Depth.tree V H(a 1)j))
 (lb:derives G(Le(step dl i)h))(rb:derives G(Le(step dr j)k)):
 derives G(output e a z).
Proof.
 assert(less:derives G(Le(Succ(Add i j))(Add h k))).
 { destruct dl,dr;try discriminate.
   - eapply transitive;[apply ComparisonQuery.peel_left;exact lb|apply ArithmeticAdditionOrder.right_monotone,ArithmeticCallBounds.forget_successor,rb].
   - eapply transitive;[apply ComparisonQuery.peel_left;exact lb|apply ArithmeticAdditionOrder.right_monotone,rb].
   - eapply transitive;[apply ComparisonQuery.peel_right;exact rb|apply ArithmeticAdditionOrder.left_monotone,lb]. }
 pose(r:=and_right _ _ _ source). pose(n:=and_right _ _ _ r). pose(t:=and_right _ _ _ n).
 exact(CommonSlot.read G e V H height (Add h k) z i j (a 0)(a 1)(a 2)(a 3)(a 4)(a 5)(a 6)(a 7)(a 8)(a 9)(a 10)(a 11)
  sg fits digit ih less left right (and_left _ _ _ source)(and_left _ _ _ r)(and_left _ _ _ n)(and_left _ _ _ t)(and_right _ _ _ t)).
Qed.
Theorem at_slot G e a V H height h k z dl dr (nontrivial:orb dl dr=true)
 (sg:derives G(ArithmeticTowerSyntax.segment height(e 7)(e 6)(e 5)))
 (fits:derives G(Le(CommonSlot.start e(Add h k))height))(digit:derives G(CommonSlot.mark e(Add h k)z))
 (ih:derives G(History.prior e V H(Add h k)))(source:derives G(rows e a))
 (left:derives G(credit dl V H(a 0)h))(right:derives G(credit dr V H(a 1)k)):
 derives G(output e a z).
Proof.
 eapply enter;[exact left|]. intros I f i mf lb hp.
 pose proof(mf _ right)as R;rewrite credit_ren in R.
 eapply enter;[exact R|]. intros J g j mg rb hq.
 rewrite ArithmeticDomainSyntax.rename_formula_comp,output_ren.
 set(u:=fun b=>g(f b)).
 assert(m:mv G J u)by(intros A p;unfold u;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(mg _ (mf _ p))).
 pose proof(m _ sg)as seg;rewrite ArithmeticTowerRowSyntax.segment_rename in seg.
 pose proof(m _ fits)as F;cbn[rename_formula]in F;unfold CommonSlot.start in F;rewrite ChildSlot.slot_ren in F.
 pose proof(m _ digit)as D;rewrite mark_ren in D.
 pose proof(m _ ih)as H0;rewrite History.prior_ren in H0.
 pose proof(m _ source)as S0;rewrite rows_ren in S0.
 pose proof(mg _ hp)as L;unfold Depth.tree in L;rewrite DepthView.row_ren in L.
 pose proof(mg _ lb)as B;cbn[rename_formula]in B.
 assert(moved:rn g(step dl i)=step dl(rn g i))by(destruct dl;reflexivity).
 rewrite moved in B.
 repeat rewrite ArithmeticEquality.rename_term_comp in L. repeat rewrite ArithmeticEquality.rename_term_comp in B.
 repeat rewrite ArithmeticEquality.rename_term_comp in hq. repeat rewrite ArithmeticEquality.rename_term_comp in rb.
 exact(read_heights J (act u e)(act u a)(rn u V)(rn u H)(rn u height)(rn u h)(rn u k)
  (rn g i) j (rn u z) dl dr nontrivial seg F D H0 S0 L hq B rb).
Qed.
Print Assumptions physical_child.
Print Assumptions at_slot.
