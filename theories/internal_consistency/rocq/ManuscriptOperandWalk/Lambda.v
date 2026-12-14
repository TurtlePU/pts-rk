(** The child is read at the incremented cutoff in both simultaneously
    extended telescopes. Its actual bounded witness buys the written parent. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticShiftFunctionality ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptOperandWeakening Require Result Install.
From ManuscriptOperandConstructors Require Abstraction.
From ManuscriptOperandWalk Require Import WalkCalls Parts Readings Binder WireReadings LabelReadings.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation ext:=TypingProgram.extend. Local Abbreviation rn:=rename_term.
Lemma rebuild G p a w x y z q (t:task G p intro_lam a w)
 (s:derives G(subject_fields true p a w x))(c:derives G(classifier_fields true p a w y))(l:derives G(lambda_fields p a w z))
 (bill:derives G(Le q(bound(a 8))))
 (child:derives G(CertificateLabels.paired(p 14)(p 15)(p 10)(p 11)(Succ(Succ(a 0)))(ext(w 2)(y 0))(ext(w 3)(a 9))q(x 1)(z 1)(y 1)(a 10))):
 derives G(answer p(coordinates intro_lam a)w).
Proof.
 pose(src:=origin t);pose(S:=services src);pose(F:=funds S);pose(M:=base _ _ F).
 pose(dom:=and_left _ _ _ c);pose(body:=and_right _ _ _(and_right _ _ _ s));pose(cod:=and_left _ _ _(and_right _ _ _ c)).
 pose(md:=and_right _ _ _(and_right _ _ _ l));pose(em:=and_left _ _ _ l);pose(et:=and_right _ _ _(and_right _ _ _ c)).
 pose(same:=ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ (shift_raw _ _ M)(and_left _ _ _(and_right _ _ _ s))dom).
 assert(es:derives G(Eq(w 5)(lam(y 0)(x 1))))by(eapply transitivity;[exact(and_left _ _ _ s)|apply binary_equal;[exact same|apply eq_reflexivity]]).
 eapply(Parts.retarget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ es)(symmetry _ _ _ em)(symmetry _ _ _ et)).
 eapply(Abstraction.write G(bank p)(p 14)(p 15)(w 1)(a 0)(w 2)(w 3)(a 3)(a 4)(a 5)(a 6)(a 7)(a 8)(z 0)(y 0)(x 1)(y 1)q(z 1)(a 9)(a 10)(a 11)
 F(receiver_labels S)(label_room S)).
 - collect;apply(fits t);cbn[In];tauto.
 - exact(Workspace.field _ _ _ _ _ 3(source_row src)).
 - exact dom.
 - exact body.
 - exact cod.
 - exact md.
 - collect;first[exact(left_equality _ _ _ _ es(ShiftFrame.field _ _ _ _ _ 2(WalkCalls.subject t)))|
   exact(left_equality _ _ _ _ em(ShiftFrame.field _ _ _ _ _ 2(labels t)))|exact(left_equality _ _ _ _ et(ShiftFrame.field _ _ _ _ _ 2(classifier t)))].
 - exact(original_rows src 0 _ _ eq_refl).
 - exact(original_rows src 1 _ _ eq_refl).
 - exact(original_rows src 2 _ _ eq_refl).
 - exact bill.
 - exact child.
Qed.
Theorem abstraction:branch intro_lam.
Proof.
 apply(Readings.three intro_lam _ _ _ (subject_natural true)(classifier_natural true)(WireReadings.subject true)lambda_classifier LabelReadings.lambda).
 intros G p a w x y z t s c l;pose(src:=origin t);pose(S:=services src);pose(j:=recursive src 0 _ _ eq_refl).
 pose(v:=TypingInduction.regs[Succ(a 0);ext(a 1)(a 5);ext(a 2)(a 9);a 8;a 6;a 7;a 10]).
 pose(next:=WalkCalls.invoke G p v(Succ(w 1))(ext(w 2)(y 0))(ext(w 3)(a 9))(z 0)(x 1)(z 1)(y 1)
 S(earlier src 0 _ eq_refl)(Workspace.field _ _ _ _ _ 0 j)(Binder.lift _ _ _ _ _ t(and_left _ _ _ c))
 (and_left _ _ _(and_right _ _ _ l))(and_right _ _ _(and_right _ _ _ s))(and_right _ _ _(and_right _ _ _ l))(and_left _ _ _(and_right _ _ _ c))).
 eapply(Result.open_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ next);intros J f m q b pair;rewrite changed_output by(cbn;auto 8).
 pose proof(m _ s)as s1;pose proof(m _ c)as c1;pose proof(m _ l)as l1;rewrite subject_natural in s1;rewrite classifier_natural in c1;rewrite lambda_natural in l1.
 unfold v,TypingInduction.regs in pair,b;cbn[nth rename_term]in pair,b;unfold ext in pair;rewrite !binary_rename in pair.
 exact(rebuild _ _ _ _ _ _ _ q(moved _ _ _ _ _ _ _ m t)s1 c1 l1 b pair).
Qed.
Print Assumptions abstraction.
