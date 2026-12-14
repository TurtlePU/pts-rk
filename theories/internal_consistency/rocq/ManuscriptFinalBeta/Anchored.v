(** Rule 11 uses the four typing premises in the physical Children row. *)
From Stdlib Require Import List Lia.
From ManuscriptSignedAnchor Require Walk.
From ManuscriptFinalBeta Require Endpoint.
From ManuscriptAnnotatedEquality Require Fold.
From ManuscriptAnnotatedHandlers Require Slot.
From ManuscriptMeasuredBeta Require Rows.
From ManuscriptFormationGraph Require CutClause CutWalk RuleGraph.
From ManuscriptArithmeticDecoration Require TagInductionChildren.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticCallCongruence
 ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.

Theorem beta:Walk.branch RuleGraph.beta.
Proof.
 intros G e c a cs w _ _ outer children guards _.
 eapply(TagInductionChildren.open_list 4 G(e 0)(e 1)cs(RuleGraph.kids RuleGraph.beta a)_ eq_refl (Fold.old _ _ w)children).
 intros J f m ps count spine slots.
 destruct ps as [|p0 [|p1 [|p2 [|q [|extra rest]]]]];try discriminate.
 pose(w':=Fold.move _ _ _ _ m w).
 pose proof(m _ outer)as root;cbn [rename_formula]in root;rewrite !ArithmeticCallSyntax.pair_rename,CutClause.label_ren,CutClause.key_ren in root.
 pose(aa:=act f a).
 assert(key:derives J(Eq(ManuscriptMeasuredBeta.Rows.root aa p0 p1 p2 q)(rn f c))).
 { eapply transitivity;[|exact root];apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact spine]. }
 pose proof(m _ guards)as gd;unfold RuleGraph.guard in gd;rewrite CutWalk.values_ren in gd.
 pose proof(slots 0 ltac:(lia))as D;pose proof(slots 1 ltac:(lia))as F;pose proof(slots 2 ltac:(lia))as B;pose proof(slots 3 ltac:(lia))as U.
 assert(pack:derives J(ManuscriptMeasuredBeta.Rows.ports(rn f(e 0))(rn f(e 1))aa p0 p1 p2 q)).
 { unfold ManuscriptMeasuredBeta.Rows.ports,ManuscriptMeasuredBeta.Rows.first,ManuscriptMeasuredBeta.Rows.second,ManuscriptMeasuredBeta.Rows.third,ManuscriptMeasuredBeta.Rows.fourth,aa.
   change (rn f(nth 0(RuleGraph.kids RuleGraph.beta a)Zero))with(rn f(ManuscriptMeasuredBeta.Rows.first a))in D.
   change (rn f(nth 1(RuleGraph.kids RuleGraph.beta a)Zero))with(rn f(ManuscriptMeasuredBeta.Rows.second a))in F.
   change (rn f(nth 2(RuleGraph.kids RuleGraph.beta a)Zero))with(rn f(ManuscriptMeasuredBeta.Rows.third a))in B.
   change (rn f(nth 3(RuleGraph.kids RuleGraph.beta a)Zero))with(rn f(ManuscriptMeasuredBeta.Rows.fourth a))in U.
   unfold ManuscriptMeasuredBeta.Rows.first,ManuscriptMeasuredBeta.Rows.second,ManuscriptMeasuredBeta.Rows.third,ManuscriptMeasuredBeta.Rows.fourth in D,F,B,U.
   rewrite !ArithmeticTypedSourceTreeViews.tj_rename in D,F,B,U.
   rewrite ArithmeticArgumentPruning.unary_rename in D,F;rewrite ArithmeticBinaryConstructors.binary_rename in F,B.
   exact(and_intro _ _ _ D(and_intro _ _ _ F(and_intro _ _ _ B U))). }
 pose(sw:=Fold.source_width _ _ w'). pose(sr:=Fold.source_table _ _ w').
 change(rn f(e 0))with(act f e 0)in gd,pack;change(rn f(e 1))with(act f e 1)in gd,pack.
 rewrite sw,sr in gd,pack. rewrite Slot.task_ren,CutClause.label_ren.
 exact(Endpoint.at_key _ _ _ _ _ key(Endpoint.physical J(act f e)aa p0 p1 p2 q w' gd pack)).
Qed.
Print Assumptions beta.
