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
Theorem child G K (mode:bool) e v s c j y t (D:derives G(CutState.ready Frame.rel mode e v s))
 (P:derives G(History.past K e s))(sub:derives G(fact(e 2)(Succ(e 1))Tree[c;j]))
 (dep:derives G(DepthView.below(e 3)(e 4)c(v 2)))(step:derives G(Eq(Succ t)s))
 (adapt:CutBranches.port G Frame.rel mode e v c j y):derives G(Selected.answer(K mode) e c j y t).
Proof.
 eapply(Children.open_below _ _ _ _ _ _ dep);intros J f h m lt hr;rewrite Selected.moved.
 pose(d:=CutBranches.moved _ _ _ _ _ _ _ _ m D).
 pose(eq0:=m _ step). pose(last:=right_equality _ _ _ _ eq0(reflexive _ _)).
 pose(low:=CutBranches.smaller _ _ mode _ _ _ _ d lt).
 pose(ht:=ArithmeticDiscreteOrder.reflects _ _ _ (right_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ eq0)low)).
 pose proof(m _ sub)as src;rewrite fact_rename in src.
 exact(History.call J K mode(act f e)(rn f s)(rn f c)(rn f j)h(rn f y)(rn f(v 5))(rn f(v 6))(rn f(v 7))(rn f t)
 (Donor.history_move _ _ _ _ _ _ m P)last src hr(CutBranches.seed _ _ _ _ _ _ d)ltac:(destruct mode;exact ht)
 (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ last)(and_right _ _ _(CutBranches.bounds _ _ _ _ _ _ d)))(adapt _ _ _ m lt hr)).
Qed.

Definition not_typed op:=forall G a Z,derives G(TagPackets.typed(RuleGraph.label op a))->derives G Z.
Definition ignore K X mode op (dead:not_typed op):handler K X mode op.
Proof. intros G e v s a ps b t D _ _ _ _ _ _;intros J f qs m len links written tree.
 unfold Emit.node,Selected.link;apply imp_intro;eapply dead;apply here. Qed.

Theorem execute G K X mode e v s op a ps (D:site G X mode e v s op a ps)
 (P:derives G(History.past K e s))(observe:handler K X mode op)
 (seen:Site.borrowed K X)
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
 - eapply(Emit.retarget _ _ _ _ _ _ _ _ _ _ (key D)(label D)eq fit).
   eapply(Emit.write _ _ _ _ _ _ _ _ _ (and_left _ _ _ fund)small(right_equality _ _ _ _ prev(reflexive _ _))cap guards checks);
     [|exact(observe G e v s a ps fresh t D prev eq small guards checks port)].
   intros i y entry.
   assert(ok:i<length(RuleGraph.kids op a)).
   { assert(idx:i<length(RuleGraph.kids op fresh))by(apply nth_error_Some;congruence).
     unfold RuleGraph.kids in idx|-*;rewrite length_map in idx|-*;exact idx. }
   destruct(children D i ok)as [src dep];exact(child _ _ mode _ _ _ _ _ _ _ input P src dep prev(port i y entry)).
 - subst mode op;exact(Donor.selected _ _ _ _ _ _ _ _ _ D P seen adapt).
Qed.
Print Assumptions execute.
