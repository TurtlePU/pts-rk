(** Select the physical replay and its full-tag observation together. The
    recipient can execute the issued ports with a separate height measure. *)
From Stdlib Require Import Lists.List Lia.
From ManuscriptFormationGraph Require CutState CutCollect CutRequests CutBranches CutPlan CutWalk CutClause RuleGraph MeasuredGraft GraftBudget Children.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedReplay Require Dispatch Inputs.
From ManuscriptOriginalReplay Require Clauses.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticInductionSyntax ArithmeticTypedSourceApplicationRules ArithmeticSourceStageSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
From ManuscriptShiftInduction Require Selected Slots Emit.
From ManuscriptFullCutWalk Require History Site Donor Replay.
From ManuscriptArithmeticDecoration Require SubjectTags.
Require ManuscriptFullCutWalk.Variable ManuscriptFullCutWalk.Endpoint.
From ManuscriptFullCutObserver Require Seal Tables Schema Handler.
From ManuscriptFundedApplication Require Payment.
From ManuscriptFundedStructural Require Stage.
From ManuscriptPhysicalCutWalk Require Walk Ports Survive.
From ManuscriptFullCutSelected Require AtKey.
From PTSrk.SelfConsistency Require Import ArithmeticIndexBump.
From ManuscriptFundedVariable Require Visit CutLookup.
From ManuscriptFundedDepth Require Depth.
Local Abbreviation K:=ManuscriptFullCutObserver.Seal.observer.
Local Abbreviation X:=ManuscriptFullCutObserver.Tables.X.
Local Abbreviation Data:=ManuscriptFullCutWalk.Site.site.
Local Abbreviation lift:=ManuscriptFullCutWalk.Site.move.
Local Abbreviation prior:=ManuscriptFullCutWalk.Donor.history_move.


Definition at_donor G (e v:env):=forall J f,mv G J f->forall q h,
 derives J(CutState.stored(act f e)(rn f(v 3))q h)->
 derives J(Selected.link(K false)(act f e)(rn f(e 9))(rn f(e 10))q(rn f(v 3)))->
 derives J(Selected.link(K true)(act f e)(rn f(v 0))(rn f(v 1))q(rn f(v 3))).

Inductive issued G (mode:bool)(e v:env) s op a ps:Type:=
| Base (kind:op=RuleGraph.empty \/ op=RuleGraph.extend)(same:derives G(Eq(v 6)(v 3)))
| Graft b t (pred:derives G(Eq(Succ t)s))(label:derives G(Eq(RuleGraph.label op b)(v 3)))
   (small:Workspace.small G b(e 7))(guards:derives G(RuleGraph.guard(e 5)(e 6)op b))
   (tests:derives G(RuleGraph.tests op b))(ports:Site.ports G mode e v op a ps b)
   (observe:Emit.seal G(K mode)e op a b ps)
| Borrow (cut:mode=true)(variable:op=RuleGraph.variable) ctx
   (ports:CutPlan.selected_port G Frame.rel e v(CutPlan.at_slot ps 0)(CutPlan.at_slot(RuleGraph.kids op a)0)ctx)
   (observe:at_donor G e v).

Theorem other G mode e v s op a ps (ok:mode=true->op<>RuleGraph.variable)
 (physical:Data G X mode e v s op a ps)
 (action:CutPlan.plan G Frame.rel mode e v s op a ps):issued G mode e v s op a ps.
Proof.
 destruct action as [kind eq|b t pred lab small gd rules ports|cut var ctx donor].
 - exact(Base _ _ _ _ _ _ _ _ kind eq).
 - exact(Graft _ _ _ _ _ _ _ _ b t pred lab small gd rules ports
     (ManuscriptPhysicalCutWalk.Walk.ordinary mode op ok G e v s a ps b t physical pred lab small gd rules ports)).
 - exact(False_rect _ (ok cut var)).
Qed.

Section AtVariable.
Context {G e v s a ps n g tape w m}
 (D:Stage.data G RuleGraph.variable true e v s a ps n g tape w m)
 (site:Data G X true e v s RuleGraph.variable a ps).

Theorem surviving h code j (pred:derives G(Eq(Succ h)s))(bump:derives G(ArithmeticIndexBump.bump(w 5)j(a 5)))
 (changed:derives G(Eq(w 16)(unary TVar code)))(num:derives G(fact(e 6)(Succ(e 5))Natural[code;j])):
 issued G true e v s RuleGraph.variable a ps.
Proof.
 pose(lookup:=CutLookup.at_site _ _ _ _ _ _ _ _ _ _ _ _ D bump).
 destruct(Survive.from_lookup G true e v s a ps w tape m h code j
  (Stage.setup D)(Stage.geometry D)(Stage.fees D)(Stage.ready D)(Stage.fields D)(Stage.history D)
  (Visit.seen D)(Stage.num D)(Stage.context_row D)(Visit.orig D)(Depth.crossings(Visit.decoded D))
  (Stage.children D)pred changed num lookup)as [lab small gd tst port].
 pose(level:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(Depth.alignment(Visit.decoded D))(and_left _ _ _(Visit.orig D))).
 exact(Graft _ _ _ _ _ _ _ _ _ h pred lab small gd tst port
 (Handler.survivor _ _ _ _ _ _ _ n(w 5)site gd(and_left _ _ _(Stage.roots D))level bump)).
Qed.

Theorem hit (equal:derives G(Eq(a 5)(w 5)))
 (subject:derives G(CutSpine.act_term false e Zero(w 5)(e 16)(w 4)))
 (family:derives G(CutSpine.act_term false e Zero(w 5)(e 14)(w 17))):
 issued G true e v s RuleGraph.variable a ps.
Proof.
 pose(port:=Ports.from_offsets G _ _ _ _ _ _ _ _ (Stage.setup D)(Stage.geometry D)(Stage.fees D)
  (Stage.ready D)(Stage.fields D)(Stage.history D)(Stage.syntax D)(Stage.num D)(Stage.context_row D)
  (Stage.guard D)(Depth.crossings(Visit.decoded D))equal(Stage.children D)subject family).
 refine(Borrow _ _ _ _ _ _ _ _ eq_refl eq_refl _ port _).
 intros J f mv0 q h stored link.
 pose(d:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv0 D).
 pose(physical:=lift _ _ _ _ _ _ _ _ _ _ _ mv0 site).
 pose proof(Site.extra physical)as tables;rewrite Tables.applied in tables.
 exact(AtKey.at_hit _ _ _ _ _ _ _ _ _ _ _ _ _ d(mv0 _ equal)(Site.arity physical)tables
  (Site.key physical)(Site.label physical)stored link).
Qed.
End AtVariable.
Print Assumptions other.
Print Assumptions surviving.
Print Assumptions hit.
