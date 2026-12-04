(** The independent typing decompositions determine the four full child
    wires. The original signed node supplies exactly two equality proofs. *)
From Stdlib Require Import List.
From ManuscriptSignedApplication Require Site Decompose Combine.
From ManuscriptAnnotatedEquality Require Query Fold Clock.
From ManuscriptFinalConv Require Evidence.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticCallArguments ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation t:=Query.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation ap:=(binary TApp).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation le G n m:=(derives G(Le n m)).
Record ports G e c (a:env) p q:=Ports {
 fn:derives G(Site.physical e p(a 0)(a 1)(a 6)(a 7)(pi(a 4)(a 5)));
 arg:derives G(Site.physical e q(a 0)(a 1)(a 8)(a 9)(a 4));
 op_less:le G(Succ p)c;arg_less:le G(Succ q)c }.
Lemma move G J f e c a p q(m:mv G J f)(two:ports G e c a p q):
 ports J(act f e)(rn f c)(act f a)(rn f p)(rn f q).
Proof. destruct two as [s r paid paid'];constructor;first[exact(m _ paid)|exact(m _ paid')|
 pose proof(m _ s)as h;rewrite Site.physical_ren,ArithmeticBinaryConstructors.binary_rename in h;exact h|
 pose proof(m _ r)as h;rewrite Site.physical_ren in h;exact h]. Qed.
Lemma wires G V H z n A B F U (packet:derives G(Evidence.packet V H z n A B))
 (eq1:derives G(Eq A F))(eq2:derives G(Eq B U)):derives G(Evidence.packet V H z n F U).
Proof.
 eapply(Evidence.read _ _ _ _ _ _ _ _ packet);intros J f m x y ep rows;rewrite Evidence.moved.
 eapply Evidence.put;[| |exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ rows)))|exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ rows)))].
 - exact(ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(m _ eq1)(eq_reflexivity _ _)(and_left _ _ _ rows)).
 - exact(ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(m _ eq2)(eq_reflexivity _ _)(and_left _ _ _(and_right _ _ _ rows))).
Qed.
Theorem at_parts G e c (a:env) p q n z X Y l r (gate:Site.gate G e c(a 0)n z)(two:ports G e c a p q)
 (L:derives G(Decompose.data e(a 0)(a 1)(a 6)(a 8)X l))
 (R:derives G(Decompose.data e(a 0)(a 1)(a 7)(a 9)Y r)):
 derives G(Evidence.packet(e 5)(e 6)z n X Y).
Proof.
 destruct two as [tr1 tr2 p0 q0].
 pose(lf:=and_left _ _ _ L);pose(rf:=and_left _ _ _ R).
 pose(la:=and_left _ _ _(and_right _ _ _ L));pose(ra:=and_left _ _ _(and_right _ _ _ R)).
 pose(op:=Site.query _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ gate p0 tr1 lf rf).
 pose(arg:=Site.query _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ gate q0 tr2 la ra).
 destruct gate as [world past cap mark rw sw depth].
 eapply wires;[|exact(and_right _ _ _(and_right _ _ _ L))|exact(and_right _ _ _(and_right _ _ _ R))].
 eapply(Combine.write G e c z n(l 2)(r 2)(l 6)(r 6)world cap mark rw sw op arg).
 all:try exact(Payment.within _ _ _ _ _ 1 depth).
 all: first[exact(Payment.within _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _ lf)))|
 exact(Payment.within _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _ rf)))|
 exact(Payment.within _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _ la)))|
 exact(Payment.within _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _ ra)))].
Qed.
Lemma side_ren e d D s X p T l h f:rename_formula f(Query.side(t e)(e 2)d D s X p T l h)=
 Query.side(t(act f e))((act f e)2)(rn f d)(rn f D)(rn f s)(rn f X)(rn f p)(rn f T)(rn f l)(rn f h).
Proof. unfold Query.side,SubjectTags.row,Depth.tree;cbn [rename_formula];rewrite !fact_rename,DepthView.row_ren;
 cbn [map rn];rewrite ArithmeticTypedSourceTreeViews.tj_rename,TagPackets.ceiling_ren;reflexivity. Qed.
Theorem at_sides G e c (a:env) p q n z X Y i A l h j B r k(gate:Site.gate G e c(a 0)n z)(two:ports G e c a p q)
 (L:derives G(Query.side(t e)(e 2)(a 0)(a 1)(ap(a 6)(a 8))X i A l h))
 (R:derives G(Query.side(t e)(e 2)(a 0)(a 1)(ap(a 7)(a 9))Y j B r k)):
 derives G(Evidence.packet(e 5)(e 6)z n X Y).
Proof.
 eapply(Decompose.open_side G e _ _ _ _ _ _ _ _ _ _ (Site.world _ _ _ _ _ _ gate)L).
 intros J f m left L0;rewrite Evidence.moved.
 pose proof(m _ R)as r0;rewrite side_ren,ArithmeticBinaryConstructors.binary_rename in r0.
 pose(G0:=Site.move _ _ _ _ _ _ _ _ m gate). pose(P0:=move _ _ _ _ _ _ _ _ m two).
 eapply(Decompose.open_side J(act f e)_ _ _ _ _ _ _ _ _ _ (Site.world _ _ _ _ _ _ G0)r0).
 intros I g mv right R0;rewrite Evidence.moved.
 pose proof(mv _ L0)as l0;rewrite Decompose.moved in l0.
 exact(at_parts I(act g(act f e))_ (act g(act f a))_ _ _ _ _ _ (act g left)right
 (Site.move _ _ _ _ _ _ _ _ mv G0)(move _ _ _ _ _ _ _ _ mv P0)l0 R0).
Qed.
Print Assumptions at_sides.
