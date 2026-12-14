(** Original clause data available to the remaining rule adapters.
    The two funded clauses recover their bounded seed witnesses here. *)
From Stdlib Require Import List.
From ManuscriptFormationGraph Require CutFrames CutAppGuards CutPlan CutWalk CutBranches RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFundedFrame Require Frame Across.
From ManuscriptFundedSource Require Fees Site.
From ManuscriptFundedReplay Require Inputs.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticSourceStageSelection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Definition at_rule k:=forall G mode e v s a ps Z,derives G(Inputs.ambient e)->
 derives G(CutBranches.setup e)->derives G(CutState.ready Frame.rel mode e v s)->
 derives G(Eq(RuleGraph.label k a)(v 1))->
 derives G(Eq(MeasuredGraft.digit(RuleGraph.label k a)(RuleGraph.key k a)ps)(v 0))->
 derives G(RuleGraph.guard(e 1)(e 2)k a)->derives G(RuleGraph.tests k a)->
 length ps=length(RuleGraph.kids k a)->CutPlan.source_children G e v ps(RuleGraph.kids k a)->
 (forall J f,mv G J f->CutPlan.plan J Frame.rel mode(act f e)(act f v)(rn f s) k(act f a)(map(rn f)ps)->
 derives J(rename_formula f Z))->derives G Z.
Definition other:=forall k,RuleGraph.rank k<>6->RuleGraph.rank k<>11->at_rule k.

Lemma recovered beta (inside:Site.at_ready beta):at_rule(CutAppGuards.tag beta).
Proof.
 intros G mode e v s a ps Z ambient setup ready label digit guards tests size children use.
 pose(geo:=and_left _ _ _ ambient);pose(fees:=and_left _ _ _(and_right _ _ _ ambient)).
 eapply(Inputs.read G e Z(and_right _ _ _(and_right _ _ _ ambient)));intros J f m n g data.
 apply(inside J mode(act f e)(act f v)(rn f s)(act f a)(map(rn f)ps)n g(rename_formula f Z)).
 - pose proof(m _ setup)as S;rewrite CutBranches.setup_ren in S;exact S.
 - pose proof(m _ geo)as F;rewrite Inputs.geom_ren in F;exact F.
 - exact(CutBranches.moved _ _ _ _ _ _ _ _ m ready).
 - exact data.
 - pose proof(m _ fees)as F;rewrite Fees.moved in F;exact F.
 - pose proof(m _ label)as L;cbn [rename_formula]in L;rewrite CutClause.label_ren in L;exact L.
 - pose proof(m _ guards)as H;unfold RuleGraph.guard in H;rewrite CutWalk.values_ren in H;exact H.
 - rewrite <-CutClause.kids_ren;exact(CutPlan.children_move _ _ _ _ _ _ _ m children).
 - intros K j move plan;rewrite ArithmeticDomainSyntax.rename_formula_comp;
   exact(use K(fun i=>j(f i))(ArithmeticSourceStageSelection.compose _ _ _ _ _ m move)
     (Across.twice K Frame.rel mode e v s beta a ps f j plan)).
Qed.
Print Assumptions recovered.
