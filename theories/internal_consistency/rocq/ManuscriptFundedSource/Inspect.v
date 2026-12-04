(** Combine a local replay with the opening of the physical request.
    A root anchor and an ordinary tape visit have the same continuation. *)
From Stdlib Require Import List.
From ManuscriptFormationGraph Require CutFrames CutAppGuards CutPlan CutWalk CutBranches CutClause RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptCutScope Require Tip.
From ManuscriptFundedFrame Require Frame Across.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFundedVisit Require Visit.
From ManuscriptFundedSource Require Fees Site.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Theorem run beta (local:Site.at_layout beta):Site.at_ready beta.
Proof.
 intros G mode e v s a ps n g Z setup geom ready data fees label guard children use.
 eapply(Visit.at_label G mode e v s n g(CutAppGuards.tag beta)a Z setup geom ready data label).
 intros J f move tape w m fits trace syntax num ctx.
 pose proof(move _ setup)as S;rewrite CutBranches.setup_ren in S.
 pose proof(move _ geom)as A;rewrite Tip.geometry_ren in A.
 pose proof(move _ data)as R;rewrite Site.original_ren in R.
 pose proof(move _ fees)as F;rewrite Fees.moved in F.
 pose proof(move _ guard)as old;rewrite Tip.guard_ren in old.
 pose(physical:=CutPlan.children_move _ _ _ _ _ _ _ move children);rewrite CutClause.kids_ren in physical.
 eapply(local J mode(act f e)(act f v)(rn f s)(act f a)(map(rn f)ps)(rn f n)(rn f g)tape w m
  (rename_formula f Z)S A(CutBranches.moved _ _ _ _ _ _ _ _ move ready) R F fits trace syntax num ctx old physical).
 intros K l next result;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use K(fun i=>l(f i))).
 - intros X p;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply next,move,p.
 - exact(Across.twice _ _ _ _ _ _ _ _ _ f l result).
Qed.
Print Assumptions run.
