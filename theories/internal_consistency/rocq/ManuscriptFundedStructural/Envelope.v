(** Open a physical original clause at its current cut or weakening tape. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticClauseRenaming.
From ManuscriptFormationGraph Require CutFrames CutPlan CutWalk CutBranches CutClause RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFundedVisit Require Visit Live.
From ManuscriptFundedSource Require Fees Site.
From ManuscriptFundedReplay Require Rules Inputs.
From ManuscriptFundedStructural Require Moves.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term.
Definition consume G k mode e v s a ps Z:=forall J f,mv G J f->
 CutPlan.plan J Frame.rel mode(act f e)(act f v)(rn f s)k(act f a)(map(rn f)ps)->derives J(rename_formula f Z).
Definition layout k:=forall G mode e v s a ps n g tape w m Z,
 derives G(CutBranches.setup e)->derives G(CutFrames.geometry e)->
 derives G(CutState.ready Frame.rel mode e v s)->derives G(Original.data e n g)->
 derives G(Fees.conditions e)->(forall i,i<19->derives G(Le(w i)(e 0)))->
 derives G(CutFrames.traces mode e w tape(v 6))->
 derives G(CutFrames.syntax mode e w(RuleGraph.label k a)(v 3))->
 derives G(fact(e 6)(Succ(e 5))Natural[w 2;m])->derives G(fact(e 6)(Succ(e 5))Context[m;w 3])->
 derives G(RuleGraph.guard(e 1)(e 2)k a)->derives G(RuleGraph.tests k a)->
 CutPlan.source_children G e v ps(RuleGraph.kids k a)->consume G k mode e v s a ps Z->derives G Z.
Lemma guard_ren k W R a f:rename_formula f(RuleGraph.guard W R k a)=RuleGraph.guard(rn f W)(rn f R)k(act f a).
Proof. unfold RuleGraph.guard;apply CutWalk.values_ren. Qed.
Lemma tests_ren k a f:rename_formula f(RuleGraph.tests k a)=RuleGraph.tests k(act f a).
Proof. apply ArithmeticFormulaActions.rename_subst_formula. Qed.
Lemma next G J f k mode e v s a ps Z (move:mv G J f)(use:consume G k mode e v s a ps Z):
 consume J k mode(act f e)(act f v)(rn f s)(act f a)(map(rn f)ps)(rename_formula f Z).
Proof. intros K l m plan;rewrite ArithmeticDomainSyntax.rename_formula_comp;exact(use _ _ (Live.compose _ _ _ _ _ move m)(Moves.twice _ _ _ _ _ _ _ _ _ _ _ plan)). Qed.
Lemma finish G k mode e v s a ps Z(use:consume G k mode e v s a ps Z)(plan:CutPlan.plan G Frame.rel mode e v s k a ps):derives G Z.
Proof.
 rewrite <-(ArithmeticInductionSyntax.rename_identity Z);apply(use G id).
 - intros X p;rewrite ArithmeticInductionSyntax.rename_identity;exact p.
 - rewrite ArithmeticClauseRenaming.term_identity.
   replace(map(rn id)ps)with ps by(rewrite(map_ext (rn id)id)by apply ArithmeticClauseRenaming.term_identity;apply eq_sym,map_id).
   refine(Moves.plan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ plan);intro;unfold act;apply eq_sym,ArithmeticClauseRenaming.term_identity.
Qed.
Lemma ready G mode e v s a ps n g k Z (local:layout k)
 (ambient:derives G(Inputs.ambient e))(setup:derives G(CutBranches.setup e))(req:derives G(CutState.ready Frame.rel mode e v s))
 (data:derives G(Original.data e n g))(label:derives G(Eq(RuleGraph.label k a)(v 1)))
 (guard:derives G(RuleGraph.guard(e 1)(e 2)k a))(tests:derives G(RuleGraph.tests k a))
 (children:CutPlan.source_children G e v ps(RuleGraph.kids k a))(use:consume G k mode e v s a ps Z):derives G Z.
Proof.
 pose(geo:=and_left _ _ _ ambient);pose(fees:=and_left _ _ _(and_right _ _ _ ambient)).
 eapply(Visit.at_label G mode e v s n g k a Z setup geo req data label).
 intros J f mv0 tape w m fields tr sy num ctx.
 apply(local J mode(act f e)(act f v)(rn f s)(act f a)(map(rn f)ps)(rn f n)(rn f g)tape w m(rename_formula f Z)).
 - rewrite <-CutBranches.setup_ren;apply mv0,setup.
 - rewrite <-Inputs.geom_ren;apply mv0,geo.
 - exact(CutBranches.moved _ _ _ _ _ _ _ _ mv0 req).
 - rewrite <-Site.original_ren;apply mv0,data.
 - rewrite <-Fees.moved;apply mv0,fees.
 - exact fields.
 - exact tr.
 - exact sy.
 - exact num.
 - exact ctx.
 - pose proof(mv0 _ guard)as h;rewrite guard_ren in h;exact h.
 - rewrite <-tests_ren;exact(mv0 _ tests).
 - rewrite <-CutClause.kids_ren;exact(CutPlan.children_move _ _ _ _ _ _ _ mv0 children).
 - exact(next _ _ _ _ _ _ _ _ _ _ _ mv0 use).
Qed.
Theorem rule k (local:layout k):Rules.at_rule k.
Proof.
 intros G mode e v s a ps Z ambient setup req label digit guard tests len children use.
 eapply(Inputs.read G e Z(and_right _ _ _(and_right _ _ _ ambient)));intros J f m n g data.
 apply(ready J mode(act f e)(act f v)(rn f s)(act f a)(map(rn f)ps)n g k(rename_formula f Z)local).
 - rewrite <-(Inputs.applied e)in ambient;pose proof(m _ ambient)as b;rewrite ArithmeticFormulaActions.rename_subst_formula,Inputs.applied in b;exact b.
 - rewrite <-CutBranches.setup_ren;apply m,setup.
 - exact(CutBranches.moved _ _ _ _ _ _ _ _ m req).
 - exact data.
 - pose proof(m _ label)as L;cbn [rename_formula]in L;rewrite CutClause.label_ren in L;exact L.
 - pose proof(m _ guard)as h;rewrite guard_ren in h;exact h.
 - rewrite <-tests_ren;apply m,tests.
 - rewrite <-CutClause.kids_ren;exact(CutPlan.children_move _ _ _ _ _ _ _ m children).
 - exact(next _ _ _ _ _ _ _ _ _ _ _ m use).
Qed.
Print Assumptions rule.
