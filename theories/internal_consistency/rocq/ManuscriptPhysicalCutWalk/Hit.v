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
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticInductionSyntax ArithmeticTypedSourceApplicationRules ArithmeticSourceStageSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
From ManuscriptShiftInduction Require Selected Slots Emit.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptFullCutWalk Require Site History.

From ManuscriptFullCutWalk Require Donor.
From ManuscriptFullCutObserver Require Seal Tables.
From ManuscriptFullCutSelected Require AtKey.
From ManuscriptFundedStructural Require Stage.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFundedVariable Require Visit Hit.
From ManuscriptPhysicalCutWalk Require Ports.
Local Abbreviation K:=Seal.observer.
Local Abbreviation X:=Tables.X.

Theorem borrow G e v s a ps n g tape w m ctx p k
 (D:Stage.data G RuleGraph.variable true e v s a ps n g tape w m)
 (site:ManuscriptFullCutWalk.Site.site G X true e v s RuleGraph.variable a ps)
 (hit:derives G(Eq(a 5)(w 5)))
 (P:derives G(History.past K e s))(row:derives G(CutState.stored e ctx p k))
 (strict:le G(Succ(CutCredit.weak k(e 11)))s)
 (seek:CutRequests.seek G Frame.rel false e(e 9)(e 10)(e 11)(v 3)p ctx k):
 derives G(Selected.answer(K true)e(v 0)(v 1)(v 3)s).
Proof.
 pose(F:=ManuscriptFullCutWalk.Site.setup site);pose(bounds:=CutBranches.bounds _ _ _ _ _ _ (Stage.ready D)).
 pose(less:=ArithmeticCallBounds.forget_successor _ _ _ strict).
 pose(src:=and_right _ _ _(and_right _ _ _ F)).
 pose(ans:=History.call G K false e s _ _ _ _ _ _ _ _ P strict(and_left _ _ _ src)(and_right _ _ _ src)row
  (reflexive _ _)(transitive _ _ _ _ less(and_right _ _ _ bounds))seek).
 eapply(Selected.read _ _ _ _ _ _ _ _ ans);intros J f q h mv0 stored paid link;rewrite Selected.moved.
 pose(d:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv0 D).
 pose(physical:=ManuscriptFullCutWalk.Site.move _ _ _ _ _ _ _ _ _ _ _ mv0 site).
 pose proof(ManuscriptFullCutWalk.Site.extra physical)as tables;rewrite Tables.applied in tables.
 apply(Selected.put _ _ _ _ _ _ _ q h stored(transitive _ _ _ _ paid(mv0 _ less))
  (mv0 _ (transitive _ _ _ _ (and_right _ _ _ bounds)(CutBranches.cap_width _ _ F)))).
 exact(AtKey.at_hit _ _ _ _ _ _ _ _ _ _ _ _ _ d(mv0 _ hit)(ManuscriptFullCutWalk.Site.arity physical)tables(ManuscriptFullCutWalk.Site.key physical)(ManuscriptFullCutWalk.Site.label physical)stored link).
Qed.

Theorem at_site G e v s a ps n g tape w m
 (D:Stage.data G RuleGraph.variable true e v s a ps n g tape w m)
 (site:ManuscriptFullCutWalk.Site.site G X true e v s RuleGraph.variable a ps)(P:derives G(History.past K e s))
 (hit:derives G(Eq(a 5)(w 5))):derives G(Selected.answer(K true)e(v 0)(v 1)(v 3)s).
Proof.
 pose(offsets:=Hit.offsets _ _ _ _ _ _ _ _ _ _ _ D hit).
 pose(view:=Ports.from_offsets G _ _ _ _ _ _ _ _ (Stage.setup D)(Stage.geometry D)(Stage.fees D)
  (Stage.ready D)(Stage.fields D)(Stage.history D)(Stage.syntax D)(Stage.num D)(Stage.context_row D)
  (Stage.guard D)(Depth.crossings(Visit.decoded D))hit(Stage.children D)(and_left _ _ _ offsets)(and_right _ _ _ offsets)).
 destruct(ManuscriptFullCutWalk.Site.children site 0 ltac:(cbn;lia))as [src below].
 eapply(Children.open_below _ _ _ _ _ _ below);intros J f h mf edge depth;rewrite Selected.moved.
 destruct(view J f h mf edge depth)as [request donor].
 pose(d:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mf D).
 pose(s1:=ManuscriptFullCutWalk.Site.move _ _ _ _ _ _ _ _ _ _ _ mf site);pose(past:=ManuscriptFullCutWalk.Donor.history_move _ _ _ _ _ _ mf P).
 pose(strict:=CutBranches.smaller _ _ true _ _ _ _ (Stage.ready d)edge).
 pose(bounds:=CutBranches.bounds _ _ _ _ _ _ (Stage.ready d)).
 pose proof(mf _ src)as source;rewrite fact_rename in source.
 pose(context:=History.call J K true _ _ _ _ _ _ _ _ _ _ past strict source depth
  (CutBranches.seed _ _ _ _ _ _ (Stage.ready d))(reflexive _ _)
  (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ strict)(and_right _ _ _ bounds))request).
 eapply(Selected.read _ _ _ _ _ _ _ _ context);intros L l p k ml row paid unused;rewrite Selected.moved.
 pose(d2:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ml d).
 pose(s2:=ManuscriptFullCutWalk.Site.move _ _ _ _ _ _ _ _ _ _ _ ml s1).
 pose(b:=CutBranches.bounds _ _ _ _ _ _ (Stage.ready d2)).
 pose(fee:=transitive _ _ _ _ (CutCredit.donor _ _ _ _ _ _ (ml _ edge)paid)(and_left _ _ _ b)).
 eapply(borrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ d2 s2 (ml _ (mf _ hit))(ManuscriptFullCutWalk.Donor.history_move _ _ _ _ _ _ ml past)row fee).
 apply(donor L l p k ml row).
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact fee|].
 exact(transitive _ _ _ _ (and_right _ _ _ b)(CutBranches.cap_width _ _ (Stage.setup d2))).
Qed.
Print Assumptions at_site.
