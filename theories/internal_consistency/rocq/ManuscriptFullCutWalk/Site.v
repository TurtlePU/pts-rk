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
From ManuscriptShiftInduction Require Selected Slots Emit Replay.
From ManuscriptArithmeticDecoration Require SubjectTags.
Local Abbreviation instruction := ManuscriptShiftInduction.Replay.instruction.
Record site G X (mode:bool) (e v:env) s op a ps:Type:=Site {
 extra:derives G(subst_formula e X);ambient:derives G(Inputs.ambient e);setup:derives G(CutBranches.setup e);
 ready:derives G(CutState.ready Frame.rel mode e v s);
 label:derives G(Eq(RuleGraph.label op a)(v 1));key:derives G(Eq(RuleGraph.digit op a ps)(v 0));
 guard:derives G(RuleGraph.guard(e 1)(e 2)op a);tests:derives G(RuleGraph.tests op a);
 arity:length ps=length(RuleGraph.kids op a);children:CutPlan.source_children G e v ps(RuleGraph.kids op a)
}.
Arguments extra {_ _ _ _ _ _ _ _ _} _.
Arguments ambient {_ _ _ _ _ _ _ _ _} _.
Arguments setup {_ _ _ _ _ _ _ _ _} _.
Arguments ready {_ _ _ _ _ _ _ _ _} _.
Arguments label {_ _ _ _ _ _ _ _ _} _.
Arguments key {_ _ _ _ _ _ _ _ _} _.
Arguments guard {_ _ _ _ _ _ _ _ _} _.
Arguments tests {_ _ _ _ _ _ _ _ _} _.
Arguments arity {_ _ _ _ _ _ _ _ _} _.
Arguments children {_ _ _ _ _ _ _ _ _} _.
Definition ports G (mode:bool) (e v:env) op a ps b:=forall i y,nth_error(RuleGraph.kids op b)i=Some y->
 CutBranches.port G Frame.rel mode e v(CutPlan.at_slot ps i)(CutPlan.at_slot(RuleGraph.kids op a)i)y.
Definition handler (K:bool->formula) X mode op:=forall G e v s a ps b t,site G X mode e v s op a ps->
 derives G(Eq(Succ t)s)->derives G(Eq(RuleGraph.label op b)(v 3))->Workspace.small G b(e 7)->
 derives G(RuleGraph.guard(e 5)(e 6)op b)->derives G(RuleGraph.tests op b)->ports G mode e v op a ps b->
 Emit.seal G (K mode) e op a b ps.

Lemma ambient_ren e f:rename_formula f(Inputs.ambient e)=Inputs.ambient(act f e).
Proof. rewrite <-(Inputs.applied e),ArithmeticFormulaActions.rename_subst_formula,Inputs.applied;reflexivity. Qed.
Lemma move G X mode e v s op a ps J f (m:mv G J f)(D:site G X mode e v s op a ps):
 site J X mode(act f e)(act f v)(rn f s)op(act f a)(map(rn f)ps).
Proof.
 constructor.
 - pose proof(m _ (extra D))as h;rewrite ArithmeticFormulaActions.rename_subst_formula in h;exact h.
 - rewrite <-ambient_ren;exact(m _ (ambient D)).
 - rewrite <-CutBranches.setup_ren;exact(m _ (setup D)).
 - exact(CutBranches.moved _ _ _ _ _ _ _ _ m(ready D)).
 - pose proof(m _ (label D))as h;cbn [rename_formula]in h;rewrite CutClause.label_ren in h;exact h.
 - pose proof(m _ (key D))as h;cbn [rename_formula]in h;rewrite Emit.digit_ren in h;exact h.
 - pose proof(m _ (guard D))as h;unfold RuleGraph.guard in h;rewrite CutWalk.values_ren in h;exact h.
 - pose proof(m _ (tests D))as h;unfold RuleGraph.tests in h;rewrite ArithmeticFormulaActions.rename_subst_formula in h;exact h.
 - rewrite <-CutClause.kids_ren,!length_map;exact(arity D).
 - rewrite <-CutClause.kids_ren;exact(CutPlan.children_move _ _ _ _ _ _ _ m(children D)).
Qed.
(** The handler sees the very borrowed frame and completed context that
    seeded the weak call. Its output concerns that same returned proof q. *)
Definition borrowed (K:bool->formula) X := forall G e v s a ps,
 site G X true e v s RuleGraph.variable a ps ->
 forall tape ctx seed base q height,
 derives G(CutRequests.match_frame Frame.rel false e tape(e 10)(v 3)ctx) ->
 derives G(CutState.stored e ctx seed base) ->
 derives G(CutState.stored e(v 3)q height) ->
 derives G(Selected.link(K false)e(e 9)(e 10)q(v 3)) ->
 derives G(Selected.link(K true)e(v 0)(v 1)q(v 3)).

Lemma weak_site G X e v s op a ps (D:site G X false e v s op a ps):
 Replay.site G X e v s op a ps.
Proof. exact(Replay.Site _ _ _ _ _ _ _ _ (extra D)(ambient D)(setup D)(ready D)
 (label D)(key D)(guard D)(tests D)(arity D)(children D)). Qed.

Definition weak_handler K X op (weak:Replay.handler(K false) X op): handler K X false op.
Proof.
 intros G e v s a ps b t D;exact(weak G e v s a ps b t(weak_site _ _ _ _ _ _ _ _ D)).
Qed.
Print Assumptions weak_handler.
