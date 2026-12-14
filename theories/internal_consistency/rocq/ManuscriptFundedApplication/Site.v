(** The local source data persist through existential choices of images.
    The destination numeral on the tape identifies its context depth. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalFunctionality ArithmeticTermTowerBounds
 ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticOffsetShiftProgram.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppTips CutBranches CutPlan CutClause RuleGraph.
From ManuscriptCutScope Require Board Tip.
From ManuscriptCutOffset Require Bank Actions Allocate.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFundedApplication Require Images.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation tag:=RuleGraph.application.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation edge mode e w:=(CutSpine.act_term mode e(w 5)(w 4)).
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Definition bill(e:env):=And(Le(it 261(e 7))(e 0))(And(Le(Board.price(e 1))(e 7))
 (And(Le(Bank.images(e 1))(e 19))(And(Le(e 19)(e 7))(And(Le(Bank.receiver(e 1))(e 5))(Le(it 2(e 1))(e 7)))))).
Lemma bill_ren e f:rename_formula f(bill e)=bill(act f e).
Proof. unfold bill,Board.price;cbn [rename_formula];rewrite !ArithmeticTermTowerBounds.iterate_rename,Allocate.images_ren,Allocate.receiver_ren;reflexivity. Qed.
Record data G mode (e w a:env) tape Y seed base g:Type:=Data{
 setup:derives G(CutBranches.setup e);
 geo:derives G(CutFrames.geometry e);
 roots:derives G(Original.data e base g);
 fees:derives G(bill e);
 layout:derives G(Frame.layout mode e w tape(RuleGraph.label tag a)Y seed);
 guard:derives G(RuleGraph.guard(e 1)(e 2)tag a);
 product:derives G(Le(pi(a 4)(a 5))(e 1))
}.
Arguments setup {_ _ _ _ _ _ _ _ _ _} _.
Arguments geo {_ _ _ _ _ _ _ _ _ _} _.
Arguments roots {_ _ _ _ _ _ _ _ _ _} _.
Arguments fees {_ _ _ _ _ _ _ _ _ _} _.
Arguments layout {_ _ _ _ _ _ _ _ _ _} _.
Arguments guard {_ _ _ _ _ _ _ _ _ _} _.
Arguments product {_ _ _ _ _ _ _ _ _ _} _.
Lemma layout_ren mode e w tape j y seed f:rename_formula f(Frame.layout mode e w tape j y seed)=
 Frame.layout mode(act f e)(act f w)(rn f tape)(rn f j)(rn f y)(rn f seed).
Proof. rewrite <-Frame.packet,RoundLogic.call_ren,map_app;unfold front;rewrite map_map;apply Frame.packet. Qed.
Lemma move G J f mode e w a tape Y seed base g (m:mv G J f)(D:data G mode e w a tape Y seed base g):
 data J mode(act f e)(act f w)(act f a)(rn f tape)(rn f Y)(rn f seed)(rn f base)(rn f g).
Proof.
 destruct D as [s geo r fee l gd fit];constructor.
 - rewrite <-CutBranches.setup_ren;apply m,s.
 - pose proof(m _ geo)as h;rewrite Tip.geometry_ren in h;exact h.
 - pose proof(m _ r)as h;unfold Original.data in h;cbn[rename_formula]in h;rewrite !fact_rename in h;exact h.
 - rewrite <-bill_ren;apply m,fee.
 - pose proof(m _ l)as h;rewrite layout_ren,CutClause.label_ren in h;exact h.
 - exact(eq_rect _ (derives J)(m _ gd)_ (Tip.guard_ren false _ _ a f)).
 - pose proof(m _ fit)as h;cbn[rename_formula]in h;rewrite ArithmeticBinaryConstructors.binary_rename in h;exact h.
Qed.
Section projections.
Context {G mode e w a tape Y seed base g}(D:data G mode e w a tape Y seed base g).
Definition trace:=and_left _ _ _(and_left _ _ _(layout D)).
Definition syntax:=and_right _ _ _(and_left _ _ _(layout D)).
Definition tip:=CutAppTips.certified _ _ _ _ _ _ (geo D)(setup D)trace.
Definition old:=and_left _ _ _(and_right _ _ _(setup D)).
Definition dest:=and_left _ _ _(and_left _ _ _(setup D)).
Definition depth (same:derives G(Eq(a 0)(w 0))):Depth.facts G mode e w base(a 2).
Proof.
 eapply Depth.from_frame;[exact(setup D)|exact(geo D)|exact trace|exact(and_left _ _ _(roots D))|
 exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(roots D)))))|].
 exact(two_equal _ _ _ _ _ _ _ _ same(eq_reflexivity _ _)(Board.original_number G false a _ _(guard D))).
Qed.
Definition physical:derives G(Actions.physical e):=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(geo D))))).
Definition context_at n (num:derives G(row e Natural[w 2;n])):derives G(row e Context[n;w 3]).
Proof.
 pose(valid:=and_right _ _ _(layout D)).
 eapply(RoundLogic.eliminate G 1 _ Frame.witness[w 2;w 3]e _ valid);intros J f m t bound dat.
 change(derives J(RoundLogic.call Frame.witness[t 0;rn f(w 2);rn f(w 3)](act f e)))in dat;rewrite Frame.literal in dat.
 pose proof(m _ num)as select;rewrite fact_rename in select;pose proof(m _ dest)as md;rewrite model_rename in md.
 rewrite fact_rename;exact(two_equal _ _ _ _ _ _ _ _
 (ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ md(and_left _ _ _ dat)select)(eq_reflexivity _ _)(and_right _ _ _ dat)).
Qed.
End projections.
Record visible G mode (e w a:env) Y fn arg:Type:=Visible{
 src_depth:derives G(Eq(a 0)(w 0));src_context:derives G(Eq(a 1)(w 1));
 label:derives G(Eq(tj(w 2)(w 3)(binary TApp fn arg)(w 17))Y);
 head:derives G(edge mode e w(a 6)fn); operand:derives G(edge mode e w(a 7)arg); classifier:derives G(edge mode e w(a 8)(w 17))
}.
Arguments src_depth {_ _ _ _ _ _ _ _} _.
Lemma visible_move G J f mode e w a Y fn arg(m:mv G J f)(F:visible G mode e w a Y fn arg):
 visible J mode(act f e)(act f w)(act f a)(rn f Y)(rn f fn)(rn f arg).
Proof.
 destruct F as [d D l h u y];constructor;[exact(m _ d)|exact(m _ D)| | | |].
 - pose proof(m _ l)as q;cbn [rename_formula]in q;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename in q;exact q.
 - pose proof(m _ h)as q;rewrite Images.moved in q;exact q.
 - pose proof(m _ u)as q;rewrite Images.moved in q;exact q.
 - pose proof(m _ y)as q;rewrite Images.moved in q;exact q.
Qed.
