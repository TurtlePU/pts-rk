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
From ManuscriptFullCutWalk Require History Site Donor.
Import Site.
From ManuscriptFullCutWalk Require Replay.
Theorem graft G K X mode e v s op a ps (D:Site.site G X mode e v s op a ps)
 (P:derives G(History.past K e s)) fresh t (prev:derives G(Eq(Succ t)s))
 (eq:derives G(Eq(RuleGraph.label op fresh)(v 3)))(small:Workspace.small G fresh(e 7))
 (guards:derives G(RuleGraph.guard(e 5)(e 6)op fresh))(checks:derives G(RuleGraph.tests op fresh))
 (port:Site.ports G mode e v op a ps fresh)(observe:Emit.seal G(K mode)e op a fresh ps):
 derives G(Selected.answer(K mode)e(v 0)(v 1)(v 3)s).
Proof.
 pose(fund:=setup D);pose(input:=ready D);pose(bounds:=CutBranches.bounds _ _ _ _ _ _ input);pose(cap:=and_right _ _ _ bounds).
 pose(fit:=transitive _ _ _ _ cap(CutBranches.cap_width _ _ fund)).
 eapply(Emit.retarget _ _ _ _ _ _ _ _ _ _ (key D)(label D)eq fit).
   eapply(Emit.write _ _ _ _ _ _ _ _ _ (and_left _ _ _ fund)small(right_equality _ _ _ _ prev(reflexive _ _))cap guards checks);
     [|exact observe].
   intros i y entry.
   assert(ok:i<length(RuleGraph.kids op a)).
   { assert(idx:i<length(RuleGraph.kids op fresh))by(apply nth_error_Some;congruence).
     unfold RuleGraph.kids in idx|-*;rewrite length_map in idx|-*;exact idx. }
   destruct(children D i ok)as [src dep];exact(ManuscriptFullCutWalk.Replay.child _ _ mode _ _ _ _ _ _ _ input P src dep prev(port i y entry)).
Qed.
Theorem execute G K X mode e v s op a ps (D:site G X mode e v s op a ps)
 (P:derives G(History.past K e s))(observe:handler K X mode op)
 (other:mode=true -> op<>RuleGraph.variable)
 (action:CutPlan.plan G Frame.rel mode e v s op a ps):
 derives G(Selected.answer(K mode) e(v 0)(v 1)(v 3)s).
Proof.
 pose(fund:=setup D);pose(input:=ready D);pose(bounds:=CutBranches.bounds _ _ _ _ _ _ input);pose(cap:=and_right _ _ _ bounds).
 pose(fit:=transitive _ _ _ _ cap(CutBranches.cap_width _ _ fund)).
 destruct action as [kind eq|fresh t prev eq small guards checks port|cut var ctx adapt].
 - eapply(Selected.put _ _ _ _ _ _ _ (v 5)(v 7));[apply(CutRequests.relabel _ _ _ _ _ _ eq(CutBranches.seed _ _ _ _ _ _ input))|
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact(and_left _ _ _ bounds)]|exact fit|].
   unfold Selected.link;apply imp_intro;apply false_elim.
   pose(typing:=here G(TagPackets.typed(v 1))).
   pose(tr:=eq_subst _ _ _ (TagPackets.typed(Var 0))(under G (TagPackets.typed(v 1)) _ (ArithmeticEquality.symmetry _ _ _(label D)))).
   unfold inst in tr;rewrite !TagPackets.typed_sub in tr;pose(no:=tr typing).
   destruct op;first[solve[eapply TagPackets.not_context;exact no]|exfalso;destruct kind;discriminate].
 - exact(graft _ _ _ _ _ _ _ _ _ _ D P _ _ prev eq small guards checks port
    (observe G e v s a ps fresh t D prev eq small guards checks port)).
 - exact(False_rect _ (other cut var)).
Qed.
