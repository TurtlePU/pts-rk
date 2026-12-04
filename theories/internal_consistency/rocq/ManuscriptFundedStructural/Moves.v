(** Extensionality of actual cut plans for two successive witness openings. *)
From Stdlib Require Import List.
From ManuscriptFormationGraph Require CutBranches CutRequests CutPlan CutState RuleGraph.
From ManuscriptFundedFrame Require Across.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Lemma seek G req mode e E c j h y p A k (agree:Across.agrees e E)
 (port:CutRequests.seek G req mode e c j h y p A k):CutRequests.seek G req mode E c j h y p A k.
Proof.
 intros Z use;apply(port Z);intros J f frame mv;cbv zeta;intros fit fr;apply(use J f frame mv).
 - intros i hi;unfold act;rewrite <-(agree 0);exact(fit i hi).
 - unfold CutRequests.match_frame in *;erewrite <-RoundLogic.call_ext;[exact fr|].
   intro i;unfold act;rewrite(agree i);reflexivity.
Qed.
Lemma donor G req e E ctx y (agree:Across.agrees e E)(port:CutBranches.donor_port G req e ctx y):
 CutBranches.donor_port G req E ctx y.
Proof.
 intros J f p k mv stored.
 replace (CutState.stored(act f E)(rn f ctx)p k) with (CutState.stored(act f e)(rn f ctx)p k) in stored.
 2:{ unfold CutState.stored;unfold act;repeat rewrite agree;reflexivity. }
 rewrite <-(agree 9),<-(agree 10),<-(agree 11).
 lazymatch goal with
 | |- derives _ (Le _ _) -> _ => intro room;rewrite <-(agree 5) in room;specialize(port J f p k mv stored room)
 | _ => specialize(port J f p k mv stored)
 end.
 apply(seek _ _ _ (act f e));[intro i;unfold act;rewrite agree;reflexivity|exact port].
Qed.
Lemma plan G req mode e E v V s k a A ps
 (tables:Across.agrees e E)(wires:Across.agrees v V)(src:Across.agrees a A)
 (p:CutPlan.plan G req mode e v s k a ps):CutPlan.plan G req mode E V s k A ps.
Proof.
 destruct p as [kind eq|fresh pred before label limits guards checks ports|cut var ctx selected].
 - apply CutPlan.Base;[exact kind|rewrite <-(wires 6),<-(wires 3);exact eq].
 - refine(CutPlan.Replay _ _ _ _ _ _ _ _ _ fresh pred before _ _ _ checks _).
   + rewrite <-(wires 3);exact label.
   + rewrite <-(tables 7);exact limits.
   + rewrite <-(tables 5),<-(tables 6);exact guards.
   + intros i j idx;rewrite <-(Across.children _ _ _ src);apply(Across.port _ _ _ _ _ _ _ _ _ _ tables wires(ports i j idx)).
 - apply(CutPlan.Selected _ _ _ _ _ _ _ _ _ cut var ctx).
   rewrite <-(Across.children _ _ _ src);intros J f h m edge measured.
   rewrite <-(wires 2) in edge;rewrite <-(tables 3),<-(tables 4) in measured.
   destruct(selected J f h m edge measured)as [request remaining].
   assert(agree:Across.agrees(act f e)(act f E))by(intro i;unfold act;rewrite tables;reflexivity).
   split;[rewrite <-(wires 5),<-(wires 6),<-(wires 7);exact(seek _ _ _ _ _ _ _ _ _ _ _ _ agree request)|
          rewrite <-(wires 3);exact(donor _ _ _ _ _ _ agree remaining)].
Qed.
Theorem twice G req mode e v s k a ps f g
 (p:CutPlan.plan G req mode(act g(act f e))(act g(act f v))(rn g(rn f s))k
      (act g(act f a))(map(rn g)(map(rn f)ps))):
 CutPlan.plan G req mode(act(fun i=>g(f i))e)(act(fun i=>g(f i))v)(rn(fun i=>g(f i))s)
    k(act(fun i=>g(f i))a)(map(rn(fun i=>g(f i)))ps).
Proof.
 rewrite ArithmeticEquality.rename_term_comp,map_map in p.
 assert(eq:map(fun x=>rn g(rn f x))ps=map(rn(fun i=>g(f i)))ps)by(apply map_ext;intro;apply ArithmeticEquality.rename_term_comp).
 rewrite eq in p;refine(plan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p);intro i;apply ArithmeticEquality.rename_term_comp.
Qed.
Print Assumptions twice.
