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
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticDomainSyntax ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticInductionSyntax ArithmeticTypedSourceApplicationRules ArithmeticSourceStageSelection.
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



From ManuscriptAnnotatedRetag Require Tight Plans Account Borrow.
From ManuscriptMeasuredCut Require Planning Transport.
From ManuscriptFundedFrame Require Across.
Local Abbreviation req:=Planning.request.

Local Abbreviation result mode e v s:=(Selected.answer(Tight.obs mode)e(v 0)(v 1)(v 3)s).

Theorem base {G mode e E v s S op a ps}(D:Account.job G mode e E v s S op a ps)
 (kind:op=RuleGraph.empty \/ op=RuleGraph.extend)(eq:derives G(Eq(v 6)(v 3))):
 derives G(result mode e v s).
Proof.
 pose(bounds:=CutBranches.bounds _ _ _ _ _ _ (Account.state D));pose(cap:=and_right _ _ _ bounds).
 apply(Selected.put _ _ _ _ _ _ _ (v 5)(v 7));[apply(CutRequests.relabel _ _ _ _ _ _ eq(CutBranches.seed _ _ _ _ _ _ (Account.state D)))|
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact(and_left _ _ _ bounds)]|
 exact(transitive _ _ _ _ cap(CutBranches.cap_width _ _ (Account.setup D)))|].
 unfold Selected.link;apply imp_intro;apply false_elim.
 pose(typing:=here G(TagPackets.typed(v 1))).
 pose(tr:=eq_subst _ _ _ (TagPackets.typed(Var 0))(under G (TagPackets.typed(v 1)) _ (ArithmeticEquality.symmetry _ _ _(ManuscriptFullCutWalk.Site.label(Account.physical D))))).
 unfold inst in tr;rewrite !TagPackets.typed_sub in tr;pose(no:=tr typing).
 destruct op;first[solve[eapply TagPackets.not_context;exact no]|exfalso;destruct kind;discriminate].
Qed.

Theorem run {G mode e E v s S op a ps}(D:Account.job G mode e E v s S op a ps) j
 (choice:derives G(Planning.choice s j))(take:Plans.issued G mode E v S op a ps):
 derives G(result mode e v s).
Proof.
 destruct take as [kind eq|b t pred lab small gd rules ports tag|is_cut is_var ctx ports see].
 - exact(base D kind eq).
 - exact(Account.write D _ _ _ pred choice lab small gd rules ports tag).
 - subst mode op;exact(Borrow.run D _ ports see).
Qed.

Lemma choice_move G J f s j (m:mv G J f)(choice:derives G(Planning.choice s j)):
 derives J(Planning.choice(rn f s)(rn f j)).
Proof. exact(m _ choice). Qed.

Theorem ordinary {G mode e E v s S op a ps}(D:Account.job G mode e E v s S op a ps) j
 (choice:derives G(Planning.choice s j))(ok:mode=true->op<>RuleGraph.variable):
 derives G(result mode e v s).
Proof.
 pose(D0:=Account.physical D).
 eapply(Clauses.dispatch op G mode E v S a ps _ (ManuscriptFullCutWalk.Site.ambient D0)(ManuscriptFullCutWalk.Site.setup D0)
 (ManuscriptFullCutWalk.Site.ready D0)(ManuscriptFullCutWalk.Site.label D0)(ManuscriptFullCutWalk.Site.key D0)
 (ManuscriptFullCutWalk.Site.guard D0)(ManuscriptFullCutWalk.Site.tests D0)(ManuscriptFullCutWalk.Site.arity D0)(ManuscriptFullCutWalk.Site.children D0)).
 intros J f m action;rewrite Selected.moved.
 pose(d:=Account.move D J f m).
 exact(run d(rn f j)(choice_move _ _ _ _ _ m choice)(Plans.other _ _ _ _ _ _ _ _ ok(Account.physical d)action)).
Qed.

Theorem variable {G e E v s S a ps}(D:Account.job G true e E v s S RuleGraph.variable a ps) j
 (choice:derives G(Planning.choice s j)):derives G(result true e v s).
Proof.
 eapply(ManuscriptFullCutWalk.Variable.at_site _ _ _ _ _ _ _ _ (Account.physical D)).
 intros J f mf n g L l ml tape w m view;rewrite !Selected.moved.
 pose(d2:=Account.move(Account.move D J f mf)L l ml).
 eapply(Payment.open_clock _ _ _ (Payment.clock _ _ _ _ _ _ _ (Stage.ready view)(snd(Stage.children view 0 ltac:(cbn;lia))))).
 intros I i h mi pred;rewrite Selected.moved.
 pose(d3:=Account.move d2 I i mi);pose(v3:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mi view).
 eapply(ManuscriptFullCutWalk.Variable.cases _ _ _ _ _ _ _ _ _ _ _ _ v3).
 - intros A r mr hit subject family;rewrite Selected.moved.
   pose(d4:=Account.move d3 A r mr).
   exact(run d4 _ (mr _ (mi _ (ml _ (mf _ choice))))
   (Plans.hit (Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mr v3)(Account.physical d4)hit subject family)).
 - intros A r mr code idx bump changed num;rewrite Selected.moved.
   pose(d4:=Account.move d3 A r mr).
   exact(run d4 _ (mr _ (mi _ (ml _ (mf _ choice))))
   (Plans.surviving (Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mr v3)(Account.physical d4)_ code idx(mr _ pred)bump changed num)).
Qed.

Theorem at_job {G mode e E v s S op a ps}(D:Account.job G mode e E v s S op a ps):
 derives G(result mode e v s).
Proof.
 eapply(Planning.choose G s);intros J f m j sel;rewrite Selected.moved.
 pose(d:=Account.move D J f m).
 destruct mode;[destruct op|];first[exact(variable d j sel)|refine(ordinary d j sel _);congruence].
Qed.
Print Assumptions at_job.
