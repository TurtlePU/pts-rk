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



From ManuscriptAnnotatedRetag Require Tight Plans.
From ManuscriptMeasuredCut Require Planning Transport.
From ManuscriptFundedFrame Require Across.
Local Abbreviation req:=Planning.request.
Record job G mode e E v s S op a ps:=Job {
 agree:Across.agrees E(Planning.board e);clock:S=Planning.inflate(e 1)s;
 physical:Data G X mode E v S op a ps;
 setup:derives G(CutBranches.setup e);state:derives G(CutState.ready req mode e v s);
 past:derives G(Tight.past Tight.obs e s);height_room:le G(e 11)(e 0)
}.
Arguments agree {_ _ _ _ _ _ _ _ _ _} _.
Arguments physical {_ _ _ _ _ _ _ _ _ _} _.
Arguments state {_ _ _ _ _ _ _ _ _ _} _.
Arguments setup {_ _ _ _ _ _ _ _ _ _} _.
Arguments past {_ _ _ _ _ _ _ _ _ _} _.
Arguments clock {_ _ _ _ _ _ _ _ _ _} _.
Arguments height_room {_ _ _ _ _ _ _ _ _ _} _.

Lemma move {G mode e E v s S op a ps} (D:job G mode e E v s S op a ps) J f(m:mv G J f):
 job J mode(act f e)(act f E)(act f v)(rn f s)(rn f S)op(act f a)(map(rn f)ps).
Proof.
 refine(Job _ _ _ _ _ _ _ _ _ _ (Transport.aligned f e E(agree D)) _
    (ManuscriptFullCutWalk.Site.move _ _ _ _ _ _ _ _ _ _ _ m(physical D)) _
    (CutBranches.moved _ _ _ _ _ _ _ _ m(state D))(Tight.history_move _ _ _ _ _ m(past D))(m _ (height_room D))).
 - rewrite (clock D);reflexivity.
 - pose proof(m _ (setup D))as h;rewrite CutBranches.setup_ren in h;exact h.
Qed.

Lemma stored G e E j p h (same:Across.agrees E(Planning.board e))(row:derives G(CutState.stored e j p h)):
 derives G(CutState.stored E j p h).
Proof. unfold CutState.stored,Depth.tree,Depth.row;rewrite (same 7),(same 5),(same 6),(same 3),(same 4);exact row. Qed.

Lemma seal G mode e E op a b ps (same:Across.agrees E(Planning.board e))
 (tag:Emit.seal G(K mode)E op a b ps):Emit.seal G(Tight.obs mode)e op a b ps.
Proof.
 intros J f qs m len children written tree.
 pose(eqv:=Transport.aligned f e E same).
 unfold Emit.node;rewrite (Tight.link _ _ _ _ _ _ _ eqv).
 apply(tag J f qs m len).
 - intros i y idx;rewrite <-(Tight.link _ _ _ _ _ _ _ eqv);exact(children i y idx).
 - rewrite (same 5),(same 6);exact written.
 - rewrite (same 5),(same 6);exact tree.
Qed.

Section One.
Context {G mode e E v s S op a ps}(D:job G mode e E v s S op a ps).
Definition children:CutPlan.source_children G e v ps(RuleGraph.kids op a).
Proof. pose(rows:=ManuscriptFullCutWalk.Site.children(physical D));unfold CutPlan.source_children in rows|-*.
 rewrite (agree D 2),(agree D 1),(agree D 3),(agree D 4) in rows;exact rows. Qed.

Theorem write b t j (before:derives G(Eq(Succ t)S))(pick:derives G(Planning.choice s j))
 (lab:derives G(Eq(RuleGraph.label op b)(v 3)))(small:Workspace.small G b(E 7))
 (gd:derives G(RuleGraph.guard(E 5)(E 6)op b))(tests:derives G(RuleGraph.tests op b))
 (ports:ManuscriptFullCutWalk.Site.ports G mode E v op a ps b)(observation:Emit.seal G(K mode)E op a b ps):
 derives G(Selected.answer(Tight.obs mode)e(v 0)(v 1)(v 3)s).
Proof.
 rewrite (clock D) in before. pose(pred:=Planning.predecessor _ _ _ _ _ pick before).
 pose(bounds:=CutBranches.bounds _ _ _ _ _ _ (state D));pose(cap:=and_right _ _ _ bounds).
 pose(fit:=transitive _ _ _ _ cap(CutBranches.cap_width _ _ (setup D))).
 eapply(Emit.retarget _ _ _ _ _ _ _ _ _ _ (ManuscriptFullCutWalk.Site.key(physical D))(ManuscriptFullCutWalk.Site.label(physical D))lab fit).
 rewrite (agree D 7) in small;rewrite (agree D 5),(agree D 6) in gd.
 apply(Emit.write _ _ _ _ _ _ _ _ _ (and_left _ _ _(setup D))small(right_equality _ _ _ _ pred(reflexive _ _))cap gd tests);
  [|exact(seal _ _ _ _ _ _ _ _ (agree D) observation)].
 intros i y entry.
 assert(ok:i<length(RuleGraph.kids op a)).
 { assert(idx:i<length(RuleGraph.kids op b))by(apply nth_error_Some;congruence).
   unfold RuleGraph.kids in idx|-*;rewrite length_map in idx|-*;exact idx. }
 destruct(children i ok)as [src dep].
 eapply(Tight.child _ _ _ _ _ _ _ _ _ (state D)(past D)src dep pred).
 intros J f h m edge below.
 apply(Transport.seek _ _ _ _ _ _ _ _ _ _ _ (Transport.aligned f e E(agree D))).
 exact(ports i y entry J f h m edge ltac:(rewrite (agree D 3),(agree D 4);exact below)).
Qed.
End One.
Print Assumptions write.
