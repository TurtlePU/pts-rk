(** The physical product certificate contains the domain and codomain.
    Shift both actual erased premises and rebuild the same ranked axiom. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSuccessorDeductions ArithmeticPairSquaring ArithmeticOperationLeaves ArithmeticBinaryConstructors.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptErasureShift Require Induction.
From ManuscriptSignedShift Require Gather Tickets RawBuild.
From ManuscriptOperandWeakening Require Install Conversion CertificatePrice Result.
From ManuscriptOperandWalk Require Import WalkCalls Parts Formation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Lemma write G p a w A B x y(t:task G p ax_pi a w)
 (shape:derives G(Eq(w 5)(prod(a 3)(a 4)A B)))
 (sa:derives G(graph(p 6)(p 7)(w 1)(a 5)A))(sb:derives G(graph(p 6)(p 7)(Succ(w 1))(a 6)B))
 (sx:derives G(graph(p 6)(p 7)(w 1)(a 11)x))(sy:derives G(graph(p 6)(p 7)(Succ(w 1))(a 12)y)):
 derives G(answer p(coordinates ax_pi a)w).
Proof.
 pose(src:=origin t);pose(S:=services src);pose(F:=funds S);pose(M:=base _ _ F);pose(r:=shift_raw _ _ M);pose(fr:=context t).
 pose(kn:=and_left _ _ _ fr).
 pose(ex:=ManuscriptErasureShift.Induction.walk G(bank p)(a 0)(a 5)(a 11)(w 1)A x F kn(recursive src 1 _ _ eq_refl)sa sx).
 pose(ey:=ManuscriptErasureShift.Induction.walk G(bank p)(Succ(a 0))(a 6)(a 12)(Succ(w 1))B y F(ArithmeticSuccessorDeductions.successor_monotone _ _ _ kn)(recursive src 2 _ _ eq_refl)sb sy).
 pose(eh:=zero_mark _ _ _ _ _ t true eq_refl).
 pose(et:=ArithmeticOperationLeaves.shift_sort_value _ _ _ _ _ _ _ r(classifier t)).
 eapply(Parts.retarget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ shape)(symmetry _ _ _ eh)(symmetry _ _ _ et)).
 pose(c:=TypingProgram.node CProduct[a 3;a 4;a 5;a 6]);pose(d:=TypingProgram.node CProduct[a 3;a 4;A;B]).
 assert(bill:derives G(Le d(bound c))).
 { apply CertificatePrice.node_price;repeat match goal with |-CertificatePrice.fields _ (_::_) (_::_)=>apply CertificatePrice.extend| |-CertificatePrice.fields _ [] []=>apply CertificatePrice.empty end;
   first[apply ArithmeticPairSquaring.lower|exact(ShiftFrame.size _ _ _ _ _ _ r sa)|exact(ShiftFrame.size _ _ _ _ _ _ r sb)]. }
 pose(paid:=RawBuild.written_room _ (bank p) _ _ M(Workspace.field _ _ _ _ _ 3(source_row src))bill).
 pose(v:=fun i=>nth i[Succ(a 0);w 2;w 3;a 3;a 4;A;B;a 7;a 8;a 9;a 10;x;y]Zero).
 pose(l:=fun i=>nth i[a 3;a 4;A;B]Zero).
 pose(vi:=fun i (h:i<13)=>physical _ _ S _ (locals src i h)).
 pose(ss:=left_equality _ _ _ _ shape(ShiftFrame.field _ _ _ _ _ 2(subject t))).
 pose(ts:=left_equality _ _ _ _ et(ShiftFrame.field _ _ _ _ _ 2(classifier t))).
 pose(hs:=left_equality _ _ _ _ eh(ShiftFrame.field _ _ _ _ _ 2(labels t))).
 apply(Result.put _ _ _ _ _ _ _ _ _ _ _ _ _ d bill);apply and_intro.
 - apply(Install.typing _ _ _ _ _ (p 6) ax_pi v(target_six _ _ M)(six_room _ _ M)).
   + apply Install.at_field;collect;first[apply(fits t);cbn[In];tauto|apply vi;lia|
     exact(ShiftFrame.field _ _ _ _ _ 2 sa)|exact(ShiftFrame.field _ _ _ _ _ 2 sb)|exact(ShiftFrame.field _ _ _ _ _ 2 sx)|exact(ShiftFrame.field _ _ _ _ _ 2 sy)].
   + change(Install.fit G(p 6)[Succ(a 0);w 2;w 3;d;prod(a 3)(a 4)A B;sort(a 10);Zero]);collect;
     first[exact paid|exact ss|exact ts|apply zero|apply(fits t);cbn[In];tauto].
   + cbn;auto.
   + apply and_intro;[part fr|];apply and_intro;[exact ex|apply and_intro;[exact ey|apply eq_reflexivity]].
   + do 4 (apply and_intro;[eapply(old_end _ (bank p) _ _ F);first[exact(original_rows src 0 _ _ eq_refl)|exact(original_rows src 1 _ _ eq_refl)|exact(original_rows src 2 _ _ eq_refl)|exact(original_rows src 3 _ _ eq_refl)]|]);apply eq_reflexivity.
 - apply(Install.label _ _ _ (p 6) SubjectTags.product_case l(receiver_labels S)(label_room S)).
   + apply Install.at_field;collect;first[apply vi;lia|exact(ShiftFrame.field _ _ _ _ _ 2 sa)|exact(ShiftFrame.field _ _ _ _ _ 2 sb)].
   + change(Install.fit G(p 6)[d;SubjectTags.zero_sort]);collect;assumption.
   + apply eq_reflexivity.
Qed.
Theorem formation:branch ax_pi.
Proof.
 intros G p a w src req;pose(t:={|origin:=src;request:=req|});pose(S:=services src);pose(M:=base _ _(funds S)).
 eapply(Parts.product G _ _ _ (a 3)(a 4)(a 5)(a 6)_ _ (shift_raw _ _ M)(subject t)).
 intros J f m A B shape sa sb;rewrite changed_output by (cbn;auto 8).
 pose(tt:=moved _ _ _ _ _ _ _ m t);pose(fr:=context tt);pose(ss:=origin tt);pose(ff:=funds(services ss)).
 pose(aa:=mapped(rn f)a);pose(ww:=mapped(rn f)w);pose(pp:=mapped(rn f)p).
 pose(q:=Tickets.scoped(aa 0)(ww 1)(aa 11));pose(v:=Tickets.scoped(Succ(aa 0))(Succ(ww 1))(aa 12)).
 pose(kn:=and_left _ _ _ fr).
 eapply(Gather.collect [q;v] J(bank pp));[|intros K g go u found].
 - intros [|[|i]] task0 hit;cbn[nth_error]in hit;try(destruct i;discriminate);inversion hit;subst.
   + exact(Tickets.term_ticket _ _ _ _ _ (base _ _ ff)kn(Resources.erased _ _ _ _ _ ff(recursive ss 1 _ _ eq_refl))).
   + exact(Tickets.term_ticket _ _ _ _ _ (base _ _ ff)(ArithmeticSuccessorDeductions.successor_monotone _ _ _ kn)(Resources.erased _ _ _ _ _ ff(recursive ss 2 _ _ eq_refl))).
 - rewrite changed_output by (cbn;auto 8).
   pose proof(go _ shape)as sh;cbn[rename_formula]in sh;rewrite prod_ren in sh.
   pose proof(go _ sa)as s1;pose proof(go _ sb)as s2;rewrite graph_ren in s1,s2.
   exact(write _ _ _ _ (rn g A)(rn g B)(u 0 1)(u 1 1)(moved _ _ _ _ _ _ _ go tt)sh s1 s2
    (and_left _ _ _(snd(found 0 q eq_refl)))(and_left _ _ _(snd(found 1 v eq_refl)))).
Qed.
Print Assumptions formation.
