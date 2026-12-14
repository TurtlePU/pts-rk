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

Lemma history_move G K e s J f (m:mv G J f)(P:derives G(History.past K e s)):
 derives J(History.past K(act f e)(rn f s)).
Proof. pose proof(m _ P)as h;unfold History.past in h;rewrite past_ren in h;exact h. Qed.

(** Run the weak half of the same history on the fixed operand. Keep the
    very tape supplied by the selected-variable plan for its observation. *)
Lemma at_seed G K X e v s a ps ctx p k
 (D:Site.site G X true e v s RuleGraph.variable a ps)
 (P:derives G(History.past K e s))(seen:Site.borrowed K X)
 (row:derives G(CutState.stored e ctx p k))
 (strict:le G(Succ(CutCredit.weak k(e 11)))s)
 (physical:CutRequests.seek G Frame.rel false e(e 9)(e 10)(e 11)(v 3)p ctx k):
 derives G(Selected.answer(K true)e(v 0)(v 1)(v 3)s).
Proof.
 pose(F:=Site.setup D);pose(bound:=CutBranches.bounds _ _ _ _ _ _ (Site.ready D)).
 pose(le:=ArithmeticCallBounds.forget_successor _ _ _ strict).
 pose(room:=transitive _ _ _ _ (and_right _ _ _ bound)(CutBranches.cap_width _ _ F)).
 apply physical;intros J f tape m vv fits frame;rewrite Selected.moved.
 pose(d:=Site.move _ _ _ _ _ _ _ _ _ _ _ m D).
 pose(credit:=CutCredit.weak (rn f k)(rn f(e 11))).
 pose(I:=BoundedWalk.child J 8(History.body K)false(act f e)(rn f s)credit vv
 (history_move _ _ _ _ _ _ m P)(m _ strict)fits).
 rewrite History.inst_body in I.
 pose(stored:=m _ row);rewrite CutState.stored_ren in stored.
 pose(src:=and_right _ _ _(and_right _ _ _(Site.setup d))).
 pose(w:=imp_elim _ _ _ I(CutRequests.assembled _ _ false _ _ _ _ _ _ _ _ _ _ frame
 (and_left _ _ _ src)(and_right _ _ _ src)stored(reflexive _ _)(m _ (transitive _ _ _ _ le(and_right _ _ _ bound))))).
 eapply(Selected.read _ _ _ _ _ _ _ _ w);intros L g q h mg actual paid link;rewrite Selected.moved.
 pose(target:=Site.move _ _ _ _ _ _ _ _ _ _ _ mg d).
 pose proof(mg _ frame)as frm;unfold CutRequests.match_frame in frm;rewrite RoundLogic.call_ren in frm.
 pose proof(mg _ stored)as seed;rewrite CutState.stored_ren in seed.
 eapply(Selected.put _ _ _ _ _ _ _ q h actual(transitive _ _ _ _ paid(mg _ (m _ le)))(mg _ (m _ room))).
 exact(seen _ _ _ _ _ _ target _ _ _ _ _ _ frm seed actual link).
Qed.

Theorem selected G K X e v s a ps ctx
 (D:Site.site G X true e v s RuleGraph.variable a ps)
 (P:derives G(History.past K e s))(seen:Site.borrowed K X)
 (view:CutPlan.selected_port G Frame.rel e v(CutPlan.at_slot ps 0)
     (CutPlan.at_slot(RuleGraph.kids RuleGraph.variable a)0)ctx):
 derives G(Selected.answer(K true)e(v 0)(v 1)(v 3)s).
Proof.
 destruct(Site.children D 0 ltac:(cbn;lia))as [src below].
 eapply(Children.open_below _ _ _ _ _ _ below);intros J f h m edge depth;rewrite Selected.moved.
 destruct(view J f h m edge depth)as [request donor].
 pose(d:=Site.move _ _ _ _ _ _ _ _ _ _ _ m D);pose(past:=history_move _ _ _ _ _ _ m P).
 pose(strict:=CutBranches.smaller _ _ true _ _ _ _ (Site.ready d)edge).
 pose(bound:=CutBranches.bounds _ _ _ _ _ _ (Site.ready d)).
 pose proof(m _ src)as source;rewrite fact_rename in source.
 pose(context:=History.call J K true _ _ _ _ _ _ _ _ _ _ past strict source depth
  (CutBranches.seed _ _ _ _ _ _ (Site.ready d))(reflexive _ _)
  (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ strict)(and_right _ _ _ bound))request).
 eapply(Selected.read _ _ _ _ _ _ _ _ context);intros L g p k mg row paid unused;rewrite Selected.moved.
 pose(d':=Site.move _ _ _ _ _ _ _ _ _ _ _ mg d).
 pose proof(mg _ edge)as smaller.
 pose(fee:=transitive _ _ _ _ (CutCredit.donor _ _ _ _ _ _ smaller paid)
  (and_left _ _ _(CutBranches.bounds _ _ _ _ _ _ (Site.ready d')))).
 eapply(at_seed _ _ _ _ _ _ _ _ _ _ _ d' (history_move _ _ _ _ _ _ mg past)seen row fee).
 apply(donor L g p k mg row).
 pose(b:=CutBranches.bounds _ _ _ _ _ _ (Site.ready d')).
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact fee|].
 exact(transitive _ _ _ _ (and_right _ _ _ b)(CutBranches.cap_width _ _ (Site.setup d'))).
Qed.
Print Assumptions selected.
