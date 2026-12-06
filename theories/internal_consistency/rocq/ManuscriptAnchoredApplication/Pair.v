(** Branch-local evidence consists of the two literal child rows, strict
    descent inequalities, and their already-instantiated induction conclusions. *)
From Stdlib Require Import List.
From ManuscriptAnchoredApplication Require Visit.
From ManuscriptAnnotatedHandlers Require Visits Slot.
From ManuscriptAnnotatedEquality Require Query Fold Clock.
From ManuscriptSignedApplication Require Decompose Node Combine Endpoint.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptFinalConv Require Evidence.
From PTSrk.SelfConsistency Require Import ArithmeticSourceJudgmentFields ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticTypedSourceApplicationRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation t:=Query.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation ap:=(binary TApp).
Local Abbreviation pi:=(binary TPi).
Record pair G e c(a:env)p q:=Pair {
 operator:Visits.leg G e c(a 0)(a 1)(a 6)(a 7)(pi(a 4)(a 5))p;
 operand:Visits.leg G e c(a 0)(a 1)(a 8)(a 9)(a 4)q}.
Lemma move G J f e c a p q (m:mv G J f)(legs:pair G e c a p q):
 pair J(act f e)(rn f c)(act f a)(rn f p)(rn f q).
Proof.
 destruct legs as [l r]. constructor.
 - pose proof(Visits.move _ _ _ _ _ _ _ _ _ _ _ m l)as v;rewrite ArithmeticBinaryConstructors.binary_rename in v;exact v.
 - exact(Visits.move _ _ _ _ _ _ _ _ _ _ _ m r).
Qed.
Theorem at_parts G e c (a:env) p q n z X Y l r (gate:Visit.frame G e c(a 0)n z)(two:pair G e c a p q)
 (L:derives G(Decompose.data e(a 0)(a 1)(a 6)(a 8)X l))
 (R:derives G(Decompose.data e(a 0)(a 1)(a 7)(a 9)Y r)):
 derives G(Evidence.packet(e 5)(e 6)z n X Y).
Proof.
 destruct two as [op_child arg_child].
 pose(lf:=and_left _ _ _ L);pose(rf:=and_left _ _ _ R).
 pose(la:=and_left _ _ _(and_right _ _ _ L));pose(ra:=and_left _ _ _(and_right _ _ _ R)).
 pose(op:=Visit.query _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ gate op_child lf rf).
 pose(arg:=Visit.query _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ gate arg_child la ra).
 destruct gate as [world cap mark rw sw depth].
 eapply Node.wires;[|exact(and_right _ _ _(and_right _ _ _ L))|exact(and_right _ _ _(and_right _ _ _ R))].
 eapply(Combine.write G e c z n(l 2)(r 2)(l 6)(r 6)world cap mark rw sw op arg).
 all:try exact(Payment.within _ _ _ _ _ 1 depth).
 all: first[exact(Payment.within _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _ lf)))|
 exact(Payment.within _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _ rf)))|
 exact(Payment.within _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _ la)))|
 exact(Payment.within _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _ ra)))].
Qed.
Theorem at_sides G e c (a:env) p q n z X Y i A l h j B r k(gate:Visit.frame G e c(a 0)n z)(two:pair G e c a p q)
 (L:derives G(Query.side(t e)(e 2)(a 0)(a 1)(ap(a 6)(a 8))X i A l h))
 (R:derives G(Query.side(t e)(e 2)(a 0)(a 1)(ap(a 7)(a 9))Y j B r k)):
 derives G(Evidence.packet(e 5)(e 6)z n X Y).
Proof.
 eapply(Decompose.open_side G e _ _ _ _ _ _ _ _ _ _ (Visit.world _ _ _ _ _ _ gate)L).
 intros J f m left L0;rewrite Evidence.moved.
 pose proof(m _ R)as r0;rewrite Node.side_ren,ArithmeticBinaryConstructors.binary_rename in r0.
 pose(G0:=Visit.move _ _ _ _ _ _ _ _ m gate). pose(P0:=move _ _ _ _ _ _ _ _ m two).
 eapply(Decompose.open_side J(act f e)_ _ _ _ _ _ _ _ _ _ (Visit.world _ _ _ _ _ _ G0)r0).
 intros I g mv right R0;rewrite Evidence.moved.
 pose proof(mv _ L0)as l0;rewrite Decompose.moved in l0.
 exact(at_parts I(act g(act f e))_ (act g(act f a))_ _ _ _ _ _ (act g left)right
 (Visit.move _ _ _ _ _ _ _ _ mv G0)(move _ _ _ _ _ _ _ _ mv P0)l0 R0).
Qed.
Print Assumptions at_sides.
Theorem at_query G e c a p q (v:env)(world:Fold.world G e)
 (two:pair G e c a p q)(asked:derives G(Query.inputs e c(Endpoint.label a)v)):derives G(Query.output e v).
Proof.
 pose(shape:=and_left _ _ _ asked). pose(rest:=and_right _ _ _ asked).
 destruct(ArithmeticSourceJudgmentFields.ej_fields _ _ _ _ _ _ _ _ _ _ _ shape)as [d [D [s [r cls]]]].
 pose(decoded:=and_left _ _ _ rest). pose(caps:=and_right _ _ _ rest).
 pose(bank:=and_right _ _ _(and_right _ _ _ caps)). pose(sides:=and_right _ _ _(and_right _ _ _ bank)).
 pose(dep:=ArithmeticEquality.symmetry _ _ _ d). pose(ctx:=ArithmeticEquality.symmetry _ _ _ D).
 pose(L:=Decompose.aligned G e _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ sides)dep ctx(ArithmeticEquality.symmetry _ _ _ s)).
 pose(R:=Decompose.aligned G e _ _ _ _ _ _ _ _ _ _ _ (and_right _ _ _ sides)dep ctx(ArithmeticEquality.symmetry _ _ _ r)).
 pose(dn:=two_equal _ _ _ _ _ _ _ _ dep(eq_reflexivity _ _)decoded).
 pose(g:=Visit.Frame G e c(a 0)(v 5)(v 16)world (and_left _ _ _ caps)(and_left _ _ _(and_right _ _ _ caps))
  (and_left _ _ _ bank)(and_left _ _ _(and_right _ _ _ bank))dn).
 exact(at_sides G e c a p q _ _ _ _ _ _ _ _ _ _ _ _ g two L R).
Qed.
Print Assumptions at_query.
