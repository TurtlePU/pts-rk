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
From ManuscriptPhysicalCutWalk Require Hit Survive Induction Plan.
Local Abbreviation K:=ManuscriptFullCutObserver.Seal.observer.
Local Abbreviation X:=ManuscriptFullCutObserver.Tables.X.
Local Abbreviation Data:=ManuscriptFullCutWalk.Site.site.
Local Abbreviation lift:=ManuscriptFullCutWalk.Site.move.
Local Abbreviation prior:=ManuscriptFullCutWalk.Donor.history_move.

Theorem variable G e v s a ps (site:Data G X true e v s RuleGraph.variable a ps)
 (past:derives G(History.past K e s)):derives G(Selected.answer(K true)e(v 0)(v 1)(v 3)s).
Proof.
 eapply(ManuscriptFullCutWalk.Variable.at_site _ _ _ _ _ _ _ _ site).
 intros J f mf n g L l ml tape w m d;rewrite !Selected.moved.
 pose(s1:=lift _ _ _ _ _ _ _ _ _ _ _ mf site);pose(s2:=lift _ _ _ _ _ _ _ _ _ _ _ ml s1).
 pose(p1:=prior _ _ _ _ _ _ mf past);pose(p2:=prior _ _ _ _ _ _ ml p1).
 eapply(Payment.open_clock _ _ _ (Payment.clock _ _ _ _ _ _ _ (Stage.ready d)(snd(Stage.children d 0 ltac:(cbn;lia))))).
 intros I i h mi pred;rewrite Selected.moved.
 pose(d3:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mi d).
 pose(s3:=lift _ _ _ _ _ _ _ _ _ _ _ mi s2);pose(p3:=prior _ _ _ _ _ _ mi p2).
 eapply(ManuscriptFullCutWalk.Variable.cases _ _ _ _ _ _ _ _ _ _ _ _ d3).
 - intros A r mr hit subject family;rewrite Selected.moved.
   exact(Hit.at_site _ _ _ _ _ _ _ _ _ _ _
    (Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mr d3)
    (lift _ _ _ _ _ _ _ _ _ _ _ mr s3)(prior _ _ _ _ _ _ mr p3)hit).
 - intros A r mr code j bump changed idx;rewrite Selected.moved.
   exact(Survive.at_site _ _ _ _ _ _ _ _ _ _ _
    (Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mr d3)
    (lift _ _ _ _ _ _ _ _ _ _ _ mr s3)(prior _ _ _ _ _ _ mr p3)_ code j(mr _ pred)bump changed idx).
Qed.

Definition weak k:ManuscriptFullCutWalk.Site.handler K X false(ManuscriptShiftInduction.Replay.instruction k).
Proof.
 intros G e v s a ps b t D;apply(ManuscriptShiftHandler.Handler.at_rule k G e v s a ps b t);constructor.
 all:first[exact(Handler.weak_tables _ _ (ManuscriptFullCutWalk.Site.extra D))|exact(ManuscriptFullCutWalk.Site.ambient D)|exact(ManuscriptFullCutWalk.Site.setup D)|
 exact(ManuscriptFullCutWalk.Site.ready D)|exact(ManuscriptFullCutWalk.Site.label D)|exact(ManuscriptFullCutWalk.Site.key D)|
 exact(ManuscriptFullCutWalk.Site.guard D)|exact(ManuscriptFullCutWalk.Site.tests D)|exact(ManuscriptFullCutWalk.Site.arity D)|exact(ManuscriptFullCutWalk.Site.children D)].
Qed.
Definition ordinary mode op (ok:mode=true -> op<>RuleGraph.variable):
 ManuscriptFullCutWalk.Site.handler K X mode op.
Proof.
 destruct mode,op.
 all:first[exact(Handler.nonvariable SubjectTags.sort_case ltac:(discriminate))|
 exact(Handler.nonvariable SubjectTags.product_case ltac:(discriminate))|
 exact(Handler.nonvariable SubjectTags.lambda_case ltac:(discriminate))|
 exact(Handler.nonvariable SubjectTags.application_case ltac:(discriminate))|
 exact(Handler.nonvariable SubjectTags.conversion_case ltac:(discriminate))|
 exact(False_rect _ (ok eq_refl eq_refl))|
 exact(weak SubjectTags.sort_case)|exact(weak SubjectTags.variable_case)|exact(weak SubjectTags.product_case)|
 exact(weak SubjectTags.lambda_case)|exact(weak SubjectTags.application_case)|exact(weak SubjectTags.conversion_case)|
 apply ManuscriptFullCutWalk.Replay.ignore;intros G a Z;first[apply TagPackets.not_context|apply TagPackets.not_equality]].
Qed.

Lemma other G mode e v s op a ps (ok:mode=true->op<>RuleGraph.variable)
 (D:Data G X mode e v s op a ps)(P:derives G(History.past K e s)):
 derives G(Selected.answer(K mode)e(v 0)(v 1)(v 3)s).
Proof.
 eapply(Clauses.dispatch op G mode e v s a ps _ (ManuscriptFullCutWalk.Site.ambient D)(ManuscriptFullCutWalk.Site.setup D)(ManuscriptFullCutWalk.Site.ready D)
 (ManuscriptFullCutWalk.Site.label D)(ManuscriptFullCutWalk.Site.key D)(ManuscriptFullCutWalk.Site.guard D)(ManuscriptFullCutWalk.Site.tests D)
 (ManuscriptFullCutWalk.Site.arity D)(ManuscriptFullCutWalk.Site.children D)).
 intros J f m action;rewrite Selected.moved.
 exact(Plan.execute _ K X mode _ _ _ _ _ _ (lift _ _ _ _ _ _ _ _ _ _ _ m D)
 (prior _ _ _ _ _ _ m P)(ordinary mode op ok)ok action).
Qed.
Theorem step:Induction.step K X.
Proof.
 intros G mode e v s op a ps D P.
 destruct mode;[destruct op|];first[exact(variable _ _ _ _ _ _ D P)|refine(other _ _ _ _ _ _ _ _ _ D P);congruence].
Qed.

Theorem run G mode e v s (tables:derives G(subst_formula e X))(ambient:derives G(Inputs.ambient e))
 (setup:derives G(CutBranches.setup e))(fits:CutRequests.fit G e v)(request:derives G(CutState.ready Frame.rel mode e v s)):
 derives G(Selected.answer(K mode)e(v 0)(v 1)(v 3)s).
Proof.
 exact(Induction.run G K X mode e v s
  (ManuscriptFullCutWalk.Endpoint.bounded_observed _ ManuscriptFullCutObserver.Schema.bounded_K)step tables ambient setup fits request).
Qed.
Print Assumptions variable.
Print Assumptions run.
