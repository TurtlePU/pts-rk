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
Definition instruction k:=match k with SubjectTags.sort_case=>RuleGraph.sort|SubjectTags.variable_case=>RuleGraph.variable|
 SubjectTags.product_case=>RuleGraph.product|SubjectTags.lambda_case=>RuleGraph.abstraction|SubjectTags.application_case=>RuleGraph.application|
 SubjectTags.conversion_case=>RuleGraph.conversion end.
Record site G X (e v:env) s op a ps:Type:=Site {
 extra:derives G(subst_formula e X);ambient:derives G(Inputs.ambient e);setup:derives G(CutBranches.setup e);
 ready:derives G(CutState.ready Frame.rel false e v s);
 label:derives G(Eq(RuleGraph.label op a)(v 1));key:derives G(Eq(RuleGraph.digit op a ps)(v 0));
 guard:derives G(RuleGraph.guard(e 1)(e 2)op a);tests:derives G(RuleGraph.tests op a);
 arity:length ps=length(RuleGraph.kids op a);children:CutPlan.source_children G e v ps(RuleGraph.kids op a)
}.
Arguments extra {_ _ _ _ _ _ _ _} _.
Arguments ambient {_ _ _ _ _ _ _ _} _.
Arguments setup {_ _ _ _ _ _ _ _} _.
Arguments ready {_ _ _ _ _ _ _ _} _.
Arguments label {_ _ _ _ _ _ _ _} _.
Arguments key {_ _ _ _ _ _ _ _} _.
Arguments guard {_ _ _ _ _ _ _ _} _.
Arguments tests {_ _ _ _ _ _ _ _} _.
Arguments arity {_ _ _ _ _ _ _ _} _.
Arguments children {_ _ _ _ _ _ _ _} _.
Definition ports G (e v:env) op a ps b:=forall i y,nth_error(RuleGraph.kids op b)i=Some y->
 CutBranches.port G Frame.rel false e v(CutPlan.at_slot ps i)(CutPlan.at_slot(RuleGraph.kids op a)i)y.
Definition handler K X op:=forall G e v s a ps b t,site G X e v s op a ps->
 derives G(Eq(Succ t)s)->derives G(Eq(RuleGraph.label op b)(v 3))->Workspace.small G b(e 7)->
 derives G(RuleGraph.guard(e 5)(e 6)op b)->derives G(RuleGraph.tests op b)->ports G e v op a ps b->
 Emit.seal G K e op a b ps.

Lemma ambient_ren e f:rename_formula f(Inputs.ambient e)=Inputs.ambient(act f e).
Proof. rewrite <-(Inputs.applied e),ArithmeticFormulaActions.rename_subst_formula,Inputs.applied;reflexivity. Qed.
Lemma move G X e v s op a ps J f (m:mv G J f)(D:site G X e v s op a ps):
 site J X(act f e)(act f v)(rn f s)op(act f a)(map(rn f)ps).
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
Lemma history_move G K e s J f (m:mv G J f)(P:derives G(Selected.past K e s)):
 derives J(Selected.past K(act f e)(rn f s)).
Proof. pose proof(m _ P)as h;unfold Selected.past in h;rewrite past_ren in h;exact h. Qed.

Theorem child G K e v s c j y t (D:derives G(CutState.ready Frame.rel false e v s))
 (P:derives G(Selected.past K e s))(sub:derives G(fact(e 2)(Succ(e 1))Tree[c;j]))
 (dep:derives G(DepthView.below(e 3)(e 4)c(v 2)))(step:derives G(Eq(Succ t)s))
 (adapt:CutBranches.port G Frame.rel false e v c j y):derives G(Selected.answer K e c j y t).
Proof.
 eapply(Children.open_below _ _ _ _ _ _ dep);intros J f h m lt hr;rewrite Selected.moved.
 pose(d:=CutBranches.moved _ _ _ _ _ _ _ _ m D).
 pose(eq0:=m _ step). pose(last:=right_equality _ _ _ _ eq0(reflexive _ _)).
 pose(low:=CutBranches.smaller _ _ false _ _ _ _ d lt).
 pose(ht:=ArithmeticDiscreteOrder.reflects _ _ _ (right_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ eq0)low)).
 pose proof(m _ sub)as src;rewrite fact_rename in src.
 exact(Selected.call J K(act f e)(rn f s)(rn f c)(rn f j)h(rn f y)(rn f(v 5))(rn f(v 6))(rn f(v 7))(rn f t)
 (history_move _ _ _ _ _ _ m P)last src hr(CutBranches.seed _ _ _ _ _ _ d)ht
 (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ last)(and_right _ _ _(CutBranches.bounds _ _ _ _ _ _ d)))(adapt _ _ _ m lt hr)).
Qed.

Definition not_typed op:=forall G a Z,derives G(TagPackets.typed(RuleGraph.label op a))->derives G Z.
Definition ignore K X op (dead:not_typed op):handler K X op.
Proof. intros G e v s a ps b t D _ _ _ _ _ _;intros J f qs m len links written tree.
 unfold Emit.node,Selected.link;apply imp_intro;eapply dead;apply here. Qed.

Theorem execute G K X e v s op a ps (D:site G X e v s op a ps)
 (P:derives G(Selected.past K e s))(observe:handler K X op)
 (action:CutPlan.plan G Frame.rel false e v s op a ps):
 derives G(Selected.answer K e(v 0)(v 1)(v 3)s).
Proof.
 pose(fund:=setup D);pose(input:=ready D);pose(bounds:=CutBranches.bounds _ _ _ _ _ _ input);pose(cap:=and_right _ _ _ bounds).
 pose(fit:=transitive _ _ _ _ cap(CutBranches.cap_width _ _ fund)).
 destruct action as [kind eq|fresh t prev eq small guards checks port|cut var ctx adapt];[| |discriminate].
 - eapply(Selected.put _ _ _ _ _ _ _ (v 5)(v 7));[apply(CutRequests.relabel _ _ _ _ _ _ eq(CutBranches.seed _ _ _ _ _ _ input))|
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact(and_left _ _ _ bounds)]|exact fit|].
   unfold Selected.link;apply imp_intro;apply false_elim.
   pose(typing:=here G(TagPackets.typed(v 1))).
   pose(tr:=eq_subst _ _ _ (TagPackets.typed(Var 0))(under G (TagPackets.typed(v 1)) _ (ArithmeticEquality.symmetry _ _ _(label D)))).
   unfold inst in tr;rewrite !TagPackets.typed_sub in tr;pose(no:=tr typing).
   destruct op;first[solve[eapply TagPackets.not_context;exact no]|exfalso;destruct kind;discriminate].
 - eapply(Emit.retarget _ _ _ _ _ _ _ _ _ _ (key D)(label D)eq fit).
   eapply(Emit.write _ _ _ _ _ _ _ _ _ (and_left _ _ _ fund)small(right_equality _ _ _ _ prev(reflexive _ _))cap guards checks);
     [|exact(observe G e v s a ps fresh t D prev eq small guards checks port)].
   intros i y entry.
   assert(ok:i<length(RuleGraph.kids op a)).
   { assert(idx:i<length(RuleGraph.kids op fresh))by(apply nth_error_Some;congruence).
     unfold RuleGraph.kids in idx|-*;rewrite length_map in idx|-*;exact idx. }
   destruct(children D i ok)as [src dep];exact(child _ _ _ _ _ _ _ _ _ input P src dep prev(port i y entry)).
Qed.
