(** Ports depend on the entries in the raw environment. This lets two
    successive witness openings use a single renaming of the original site. *)
From Stdlib Require Import List.
From ManuscriptFormationGraph Require CutAppGuards CutPlan CutBranches CutRequests RuleGraph.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticDomainSyntax ArithmeticSubstitutionComposition.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Definition agrees (a b:env):=forall i,a i=b i.
Lemma port G req mode e E v V c j y (same:agrees e E)(wires:agrees v V)
 (p:CutBranches.port G req mode e v c j y):CutBranches.port G req mode E V c j y.
Proof.
 intros J f h m edge measured Z use.
 rewrite <- (wires 2) in edge;rewrite <-(same 3),<-(same 4) in measured.
 apply(p J f h m edge measured Z);intros K g tape move; cbv zeta; intros fits frame.
 rewrite (wires 5),(wires 6),(wires 7) in fits. rewrite (wires 6) in frame.
 apply (use K g tape move).
 - intros i hi;specialize (fits i hi);unfold act in fits|-*;rewrite <-(same 0);exact fits.
 - unfold CutRequests.match_frame in *;erewrite <-RoundLogic.call_ext;[exact frame|].
   intro i;unfold act;rewrite (same i);reflexivity.
Qed.
Lemma children k a b (same:agrees a b):RuleGraph.kids k a=RuleGraph.kids k b.
Proof. unfold RuleGraph.kids;apply map_ext;intro t;apply ArithmeticEquality.subst_term_ext,same. Qed.
Lemma plan G req mode e E v V s beta a A ps
 (tables:agrees e E)(wires:agrees v V)(source:agrees a A)
 (p:CutPlan.plan G req mode e v s(CutAppGuards.tag beta)a ps):
 CutPlan.plan G req mode E V s(CutAppGuards.tag beta)A ps.
Proof.
 destruct p as [kind eq|fresh pred before label limits guards checks ports|cut var ctx selected].
 - exfalso;destruct beta;cbn in kind;destruct kind;discriminate.
 - refine(CutPlan.Replay _ _ _ _ _ _ _ _ _ fresh pred before _ _ _ checks _).
   + rewrite <-(wires 3);exact label.
   + rewrite <-(tables 7);exact limits.
   + rewrite <-(tables 5),<-(tables 6);exact guards.
   + intros i j idx;rewrite <-(children _ _ _ source);apply (port _ _ _ _ _ _ _ _ _ _ tables wires (ports i j idx)).
 - destruct beta;discriminate.
Qed.
Theorem twice G req mode e v s beta a ps f g
 (p:CutPlan.plan G req mode(act g(act f e))(act g(act f v))(rn g(rn f s))(CutAppGuards.tag beta)
      (act g(act f a))(map(rn g)(map(rn f)ps))):
 CutPlan.plan G req mode(act(fun i=>g(f i))e)(act(fun i=>g(f i))v)(rn(fun i=>g(f i))s)
    (CutAppGuards.tag beta)(act(fun i=>g(f i))a)(map(rn(fun i=>g(f i)))ps).
Proof.
 rewrite ArithmeticEquality.rename_term_comp,map_map in p.
 assert(eq:map(fun x=>rn g(rn f x))ps=map(rn(fun i=>g(f i)))ps)by(apply map_ext;intro;apply ArithmeticEquality.rename_term_comp).
 rewrite eq in p;refine(plan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p);intro i;apply ArithmeticEquality.rename_term_comp.
Qed.
Print Assumptions twice.
