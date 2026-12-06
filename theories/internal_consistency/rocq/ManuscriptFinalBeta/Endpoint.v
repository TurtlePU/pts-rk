(** Physical beta branch of the annotated equality fold. Only the original
    Children row chooses the four proof numbers passed to the replay. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalBeta Require Visit Selected.
From ManuscriptAnnotatedEquality Require Fold Query.
From ManuscriptAnnotatedHandlers Require Select Slot.
From ManuscriptMeasuredBeta Require Rows Sides.
From ManuscriptFormationGraph Require CutClause CutWalk RuleGraph.
From ManuscriptArithmeticDecoration Require TagInductionChildren.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePremiseInduction ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticDomainSyntax ArithmeticTypedSourceApplicationRules ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Query.trace.
Lemma instance_key e p j:
 inst p(result Query.schema(acted S e)(Var 0)(shift_term j))=result Query.schema e p j.
Proof. unfold inst;rewrite result_subst,instantiate_shift_term;apply result_ext;intro i;apply instantiate_shift_term. Qed.
Lemma at_key G e k c j (eq:derives G(Eq k c))(done0:derives G(Query.task e k j)):derives G(Query.task e c j).
Proof.
 rewrite <-Query.value in done0|-*.
 pose(cast:=eq_subst G k c(result Query.schema(acted S e)(Var 0)(shift_term j))).
 rewrite !instance_key in cast;exact(cast eq done0).
Qed.
Theorem physical G e a d f b q (w:Fold.world G e)
 (guard:derives G(RuleGraph.guard(t e 20)(t e 21)RuleGraph.beta a))(four:derives G(Rows.ports(t e 20)(t e 21)a d f b q)):
 derives G(Query.task e(Rows.root a d f b q)(RuleGraph.label RuleGraph.beta a)).
Proof.
 apply Query.put;intros J g m v fit ask.
 rewrite Sides.root_ren,CutClause.label_ren in ask.
 pose(site:=Select.from_query _ _ _ _ _ _ _ _ _ ask).
 pose proof(m _ guard)as gd;unfold RuleGraph.guard in gd;rewrite CutWalk.values_ren in gd.
 pose proof(m _ four)as ch;rewrite Rows.ports_ren in ch.
 exact(Visit.from_ports J(act g e)v(act g a)(rn g d)(rn g f)(rn g b)(rn g q)(Fold.move _ _ _ _ m w)site gd ch).
Qed.
Theorem beta:Fold.branch RuleGraph.beta.
Proof.
 intros G e c a cs w _ outer children guards _.
 eapply(TagInductionChildren.open_list 4 G(e 0)(e 1)cs(RuleGraph.kids RuleGraph.beta a)_ eq_refl (Fold.old _ _ w)children).
 intros J f m ps count spine slots.
 destruct ps as [|p0 [|p1 [|p2 [|q [|extra rest]]]]];try discriminate.
 pose(w':=Fold.move _ _ _ _ m w).
 pose proof(m _ outer)as root;cbn [rename_formula]in root;rewrite !ArithmeticCallSyntax.pair_rename,CutClause.label_ren,CutClause.key_ren in root.
 pose(aa:=act f a).
 assert(key:derives J(Eq(Rows.root aa p0 p1 p2 q)(rn f c))).
 { eapply transitivity;[|exact root];apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact spine]. }
 pose proof(m _ guards)as gd;unfold RuleGraph.guard in gd;rewrite CutWalk.values_ren in gd.
 pose proof(slots 0 ltac:(lia))as D;pose proof(slots 1 ltac:(lia))as F;pose proof(slots 2 ltac:(lia))as B;pose proof(slots 3 ltac:(lia))as U.
 assert(pack:derives J(Rows.ports(rn f(e 0))(rn f(e 1))aa p0 p1 p2 q)).
 {   unfold Rows.ports,Rows.first,Rows.second,Rows.third,Rows.fourth,aa.
   change (rn f(nth 0(RuleGraph.kids RuleGraph.beta a)Zero))with(rn f(Rows.first a))in D.
   change (rn f(nth 1(RuleGraph.kids RuleGraph.beta a)Zero))with(rn f(Rows.second a))in F.
   change (rn f(nth 2(RuleGraph.kids RuleGraph.beta a)Zero))with(rn f(Rows.third a))in B.
   change (rn f(nth 3(RuleGraph.kids RuleGraph.beta a)Zero))with(rn f(Rows.fourth a))in U.
   unfold Rows.first,Rows.second,Rows.third,Rows.fourth in D,F,B,U.
   rewrite !ArithmeticTypedSourceTreeViews.tj_rename in D,F,B,U.
   rewrite ArithmeticArgumentPruning.unary_rename in D,F;rewrite ArithmeticBinaryConstructors.binary_rename in F,B.
   exact(and_intro _ _ _ D(and_intro _ _ _ F(and_intro _ _ _ B U))). }
 pose(sw:=Fold.source_width _ _ w'). pose(sr:=Fold.source_table _ _ w').
 change(rn f(e 0))with(act f e 0)in gd,pack;change(rn f(e 1))with(act f e 1)in gd,pack.
 rewrite sw,sr in gd,pack. rewrite Slot.task_ren,CutClause.label_ren.
 exact(at_key _ _ _ _ _ key(physical J(act f e)aa p0 p1 p2 q w' gd pack)).
Qed.
Print Assumptions beta.
