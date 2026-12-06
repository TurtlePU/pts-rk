(** Split a dependent application, call the two real child hypotheses at
    their own classifiers and install the transformed Substitute row. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticShiftOutputScope ArithmeticScopeViews ArithmeticBinaryConstructors ArithmeticSuccessorDeductions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptOperandScope Require Classifier.
From ManuscriptOperandWeakening Require Result Install.
From ManuscriptOperandConstructors Require Application.
From ManuscriptOperandWalk Require Import WalkCalls Parts Readings WireReadings LabelReadings.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation regs:=TypingInduction.regs.
Definition operator p (a w x y z:env) q:=CertificateLabels.paired(p 14)(p 15)(p 10)(p 11)(Succ(a 0))(w 2)(w 3)q(x 0)(z 2)(prod(a 3)(a 4)(y 0)(y 1))(a 13).
Definition argument p (a w x y z:env) q:=CertificateLabels.paired(p 14)(p 15)(p 10)(p 11)(Succ(a 0))(w 2)(w 3)q(x 1)(z 3)(y 0)(a 11).
Lemma rebuild G p a w x y z q r(t:task G p elim_app a w)
 (s:derives G(subject_fields false p a w x))(c:derives G(classifier_fields false p a w y))(l:derives G(app_fields p a w z))
 (bq:derives G(Le q(bound(a 9))))(br:derives G(Le r(bound(a 10))))
 (cq:derives G(operator p a w x y z q))(cr:derives G(argument p a w x y z r)):
 derives G(answer p(coordinates elim_app a)w).
Proof.
 pose(src:=origin t);pose(S:=services src);pose(F:=funds S);pose(M:=base _ _ F);pose(kn:=and_left _ _ _(context t)).
 pose(da:=and_left _ _ _ c);pose(db:=and_left _ _ _(and_right _ _ _ c)).
 pose(df:=and_left _ _ _(and_right _ _ _ s));pose(du:=and_right _ _ _(and_right _ _ _ s)).
 pose(es:=and_left _ _ _ s);pose(eh:=and_left _ _ _ l).
 pose(r1:=recursive src 0 _ _ eq_refl);pose(r2:=recursive src 1 _ _ eq_refl).
 pose(u0:=and_left _ _ _(Classifier.scope _ (bank p) _ _ _ _ _ _ _ F r2)).
 pose(pi:=and_right _ _ _(Classifier.scope _ (bank p) _ _ _ _ _ _ _ F r1)).
 pose(b0:=and_right _ _ _(ArithmeticScopeViews.node_children _ PiNode _ _ _ _ _ (scope_raw _ _ M)pi)).
 pose(us:=ArithmeticShiftOutputScope.output_scope _ _ _ _ _ _ _ _ _ (scope_raw _ _ M)(shift_raw _ _ M)(shift_room _ _ M)kn u0 du).
 pose(bs:=ArithmeticShiftOutputScope.output_scope _ _ _ _ _ _ _ _ _ (scope_raw _ _ M)(shift_raw _ _ M)(shift_room _ _ M)
   (ArithmeticSuccessorDeductions.successor_monotone _ _ _ kn)b0 db).
 eapply(Parts.retarget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ es)(symmetry _ _ _ eh)(eq_reflexivity _ _)).
 eapply(ManuscriptOperandConstructors.Application.write G(bank p)(p 14)(p 15)(w 1)(a 0)(w 2)(w 3)(a 3)(a 4)(a 5)(a 6)(a 7)(a 8)(a 9)(a 10)
 (y 0)(y 1)(x 0)(x 1)q r(z 2)(z 3)(a 14)(w 7)(a 11)(a 12)(a 13)F(receiver_labels S)(label_room S)).
 - collect;apply(fits t);cbn[In];tauto.
 - exact(Workspace.field _ _ _ _ _ 3(source_row src)).
 - exact da.
 - exact db.
 - exact df.
 - exact du.
 - exact(classifier t).
 - exact us.
 - exact bs.
 - collect;first[exact(left_equality _ _ _ _ es(ShiftFrame.field _ _ _ _ _ 2(WalkCalls.subject t)))|
   exact(left_equality _ _ _ _ eh(ShiftFrame.field _ _ _ _ _ 2(labels t)))|
   exact(ShiftFrame.field _ _ _ _ _ 2(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ l)))))|
   exact(ShiftFrame.field _ _ _ _ _ 2(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ l))))) ].
 - exact(original_rows src 0 _ _ eq_refl).
 - exact(original_rows src 1 _ _ eq_refl).
 - exact(original_rows src 2 _ _ eq_refl).
 - exact(original_rows src 3 _ _ eq_refl).
 - exact bq.
 - exact br.
 - exact cq.
 - exact cr.
Qed.
Lemma argument_witness G p a w x y z q(t:task G p elim_app a w)
 (s:derives G(subject_fields false p a w x))(c:derives G(classifier_fields false p a w y))(l:derives G(app_fields p a w z))
 (bq:derives G(Le q(bound(a 9))))(cq:derives G(operator p a w x y z q)):
 derives G(answer p(coordinates elim_app a)w).
Proof.
 pose(src:=origin t);pose(child:=recursive src 1 _ _ eq_refl);pose(S:=services src).
 pose(next:=WalkCalls.invoke G p(regs[a 0;a 1;a 2;a 10;a 8;a 5;a 11])(w 1)(w 2)(w 3)(z 1)(x 1)(z 3)(y 0) S
 (earlier src 1 _ eq_refl)(Workspace.field _ _ _ _ _ 0 child)(context t)ltac:(part l)ltac:(part s)ltac:(part l)ltac:(part c)).
 eapply(Result.open_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ next);intros J f m r br cr;rewrite changed_output by(cbn;auto 8).
 pose proof(m _ s)as s1;pose proof(m _ c)as c1;pose proof(m _ l)as l1;rewrite subject_natural in s1;rewrite classifier_natural in c1;rewrite app_natural in l1.
 pose proof(m _ cq)as cq1;unfold operator in cq1;rewrite Result.pair_ren,prod_ren in cq1.
 exact(rebuild _ _ _ _ _ _ _ (rn f q)r(moved _ _ _ _ _ _ _ m t)s1 c1 l1(m _ bq)br cq1 cr).
Qed.
Theorem elimination:branch elim_app.
Proof.
 apply(Readings.three elim_app _ _ _ (subject_natural false)(classifier_natural false)(WireReadings.subject false)application_classifier LabelReadings.application).
 intros G p a w x y z t s c l;pose(src:=origin t);pose(S:=services src);pose(child:=recursive src 0 _ _ eq_refl).
 pose(next:=WalkCalls.invoke G p(regs[a 0;a 1;a 2;a 9;a 7;prod(a 3)(a 4)(a 5)(a 6);a 13])(w 1)(w 2)(w 3)(z 0)(x 0)(z 2)(prod(a 3)(a 4)(y 0)(y 1))S
 (earlier src 0 _ eq_refl)(Workspace.field _ _ _ _ _ 0 child)(context t)ltac:(part l)ltac:(part s)ltac:(part l)ltac:(part c)).
 eapply(Result.open_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ next);intros J f m q b cq;rewrite changed_output by(cbn;auto 8).
 pose proof(m _ s)as s1;pose proof(m _ c)as c1;pose proof(m _ l)as l1;rewrite subject_natural in s1;rewrite classifier_natural in c1;rewrite app_natural in l1.
 rewrite prod_ren in cq;exact(argument_witness _ _ _ _ _ _ _ q(moved _ _ _ _ _ _ _ m t)s1 c1 l1 b cq).
Qed.
Print Assumptions elimination.
