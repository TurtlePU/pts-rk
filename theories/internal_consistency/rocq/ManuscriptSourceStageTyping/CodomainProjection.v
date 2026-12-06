(** Use the projection receiver on two independently selected products and
    the two selected bodies. The output is the literal successor-depth
    equation on the selected erased bodies, in the opening receiver. *)
From Stdlib Require Import List.
From ManuscriptSourceStageTyping Require CodomainView SelectedCodomain StageSorts.
From AgreementIntegration Require AgreementRebase AgreementProductView AgreementOpeningFrame AgreementProjectedRows.
From ManuscriptUntaggedEquality Require Sites Family StagePacket.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticTyping Require TypingProgram.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticOrderDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation pi:=(binary TPi).
Lemma data_ren V H n u s A B f:rename_formula f(CodomainView.data V H n u s A B)=
 CodomainView.data(rn f V)(rn f H)(rn f n)(rn f u)(rn f s)(rn f A)(rn f B).
Proof. unfold CodomainView.data;cbn[rename_formula];rewrite !fact_rename;cbn[map];rewrite AgreementProductView.product_ren;reflexivity. Qed.
Lemma copy G e p n u s (tables:derives G(Sites.tables e))(fund:AgreementProjectedRows.supply G p)
 (rw:derives G(Le(e 2)(p 2)))(sw:derives G(Le(e 4)(p 0)))
 (view:derives G(CodomainView.view(e 0)(e 4)(e 5)n u s)):derives G(CodomainView.view(e 0)(p 0)(p 1)n u s).
Proof.
 unfold CodomainView.view in view|-*.
 eapply RoundLogic.eliminate;[exact view|];intros J f m a bounds rows.
 cbn[map]in rows;rewrite CodomainView.matrix_at in rows.
 rewrite RoundLogic.locals_ren;cbn[map].
 pose proof(m _ tables)as T;rewrite Sites.tables_ren in T. pose(F:=AgreementProjectedRows.move G J f p m fund).
 pose(lift:=fun op xs=>AgreementRebase.store J _ _ _ _ _ _ _ _ op xs
  (and_left _ _ _(and_right _ _ _ T))(AgreementProjectedRows.original _ _ F)(m _ rw)
  (and_right _ _ _(and_right _ _ _ T))(AgreementProjectedRows.source _ _ F)(m _ sw)).
 exact(CodomainView.put _ _ _ _ _ _ _ (a 0)(a 1)(bounds 0 ltac:(auto with arith))(bounds 1 ltac:(auto with arith))
  (lift _ _(and_left _ _ _ rows))(lift _ _(and_right _ _ _ rows))).
Qed.
Lemma at_right G m p q n u v s t A B d
 (fund:AgreementProjectedRows.supply G p)(op:AgreementOpeningFrame.opening G p q)
 (L:derives G(CodomainView.data(p 0)(p 1)n u s A B))
 (R:derives G(CodomainView.view m(p 0)(p 1)n v t))(edge:derives G(Sites.signed(p 0)(p 1)n d u v)):
 derives G(Sites.answer(q 13)(q 14)(q 13)(Succ n)s t).
Proof.
 eapply CodomainView.take;[exact R|];intros J f C D move right;rewrite Sites.answer_ren.
 pose proof(move _ L)as left;rewrite data_ren in left. pose proof(move _ edge)as E;rewrite AgreementProductView.signed_ren in E.
 eapply (SelectedCodomain.project J (act f p)(act f q)(rn f n));[exact(AgreementProjectedRows.move _ _ _ _ move fund)|exact(AgreementOpeningFrame.move_opening _ _ _ _ _ move op)|
 exact(and_left _ _ _ left)|exact(and_left _ _ _ right)|exact E|exact(and_right _ _ _ left)|exact(and_right _ _ _ right)].
Qed.
Lemma views G m p q n u v s t d
 (fund:AgreementProjectedRows.supply G p)(op:AgreementOpeningFrame.opening G p q)
 (L:derives G(CodomainView.view m(p 0)(p 1)n u s))(R:derives G(CodomainView.view m(p 0)(p 1)n v t))
 (edge:derives G(Sites.signed(p 0)(p 1)n d u v)):
 derives G(Sites.answer(q 13)(q 14)(q 13)(Succ n)s t).
Proof. eapply CodomainView.take;[exact L|];intros J f A B move left;rewrite Sites.answer_ren.
 pose proof(move _ R)as right;rewrite CodomainView.moved in right.
 pose proof(move _ edge)as E;rewrite AgreementProductView.signed_ren in E.
 exact(at_right J _ (act f p)(act f q) _ _ _ _ _ A B _ (AgreementProjectedRows.move _ _ _ _ move fund)
  (AgreementOpeningFrame.move_opening _ _ _ _ _ move op)left right E).
Qed.
Theorem at_sites G e p q z n x y x' y' u l v r h s k t
 (tables:derives G(Sites.tables e))(fund:AgreementProjectedRows.supply G p)(op:AgreementOpeningFrame.opening G p q)
 (pr:derives G(Le z(p 2)))(ps:derives G(Le z(p 0)))(rw:derives G(Le(e 2)z))(sw:derives G(Le(e 4)z))
 (packet:derives G(StagePacket.packet e z n(pi x y)(pi x' y')))
 (L:derives G(Sites.site e n(pi x y)u l))(R:derives G(Sites.site e n(pi x' y')v r))
 (B:derives G(Sites.site e(Succ n)y h s))(D:derives G(Sites.site e(Succ n)y' k t)):
 derives G(Sites.answer(q 13)(q 14)(q 13)(Succ n)s t).
Proof.
 pose(F:=StageSorts.receive _ _ _ _ _ _ _ fund pr ps packet).
 pose(path:=Family.specialize _ _ _ _ _ _ _ _ _ _ _ _ F L R).
 pose(raw:=transitive _ _ _ _ rw pr). pose(six:=transitive _ _ _ _ sw ps).
 pose(left:=copy _ _ _ _ _ _ tables fund raw six(CodomainView.selected _ _ _ _ _ _ _ _ _ tables L B)).
 pose(right:=copy _ _ _ _ _ _ tables fund raw six(CodomainView.selected _ _ _ _ _ _ _ _ _ tables R D)).
 eapply Sites.take;[exact path|];intros J f d m _ E;rewrite Sites.answer_ren.
 pose proof(m _ left)as lv;pose proof(m _ right)as rv;rewrite CodomainView.moved in lv,rv.
 exact(views J _ (act f p)(act f q) _ _ _ _ _ d (AgreementProjectedRows.move _ _ _ _ m fund)
   (AgreementOpeningFrame.move_opening _ _ _ _ _ m op)lv rv E).
Qed.
Print Assumptions at_sites.
