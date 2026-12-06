(** The same two full-tag contracts over the physical board, with bounded recursion on the measured height of the operand. *)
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

From ManuscriptShiftInduction Require Selected.
Local Abbreviation answer := Selected.answer.

(** One bounded history contains both modes. The cut rate includes the actual
    measured height of the operand in the fixed original checker. *)
From ManuscriptMeasuredCut Require Planning Transport.
From ManuscriptFullCutObserver Require Seal.
From ManuscriptFundedFrame Require Across.
Definition body (K:bool->formula) (b:bool):=Imp(CutState.ready Planning.request b(fun i=>Var(9+i))Var(Var 8))
 (answer (K b)(fun i=>Var(9+i))(Var 0)(Var 1)(Var 3)(Var 8)).
Lemma inst_body K b e v s:instance 8(body K)b e s v=
 Imp(CutState.ready Planning.request b e v s)(answer (K b) e(v 0)(v 1)(v 3)s).
Proof.
 unfold body,instance;cbn[subst_formula];rewrite Selected.applied.
 unfold CutState.ready,Depth.tree,Depth.row;cbn[subst_formula];rewrite RoundLogic.call_sub,!fact_subst,CutState.stored_sub;destruct b;reflexivity.
Qed.
Lemma bounded_body K b (bk:forall b,bounded (K b)):bounded(body K b).
Proof. unfold body;apply bounded_imp;[|apply Selected.small,bk].
 pose proof(CutState.bounded_body Planning.request Planning.bounded_request b)as H;inversion H;assumption.
Qed.
Definition past K e s:=BoundedWalk.past(both 8(body K))e s.
Lemma call G K (b:bool) e s c j h y p A k t
 (P:derives G(past K e s))(lt:le G(Succ t)s)
 (source:derives G(fact(e 2)(Succ(e 1))Tree[c;j]))(depth:derives G(Depth.tree(e 3)(e 4)c h))
 (seed:derives G(CutState.stored e A p k))(price:le G(if b then CutCredit.cut k(e 11)h else CutCredit.weak k h)t)(cap:le G t(e 8))
 (port:CutRequests.seek G Planning.request b e c j h y p A k):derives G(answer (K b) e c j y t).
Proof.
 apply port;intros J f tape m v fits link0;rewrite Selected.moved.
 pose proof(m _ P)as pr;unfold past in pr;rewrite past_ren in pr.
 pose proof(BoundedWalk.child J 8(body K)b(act f e)(rn f s)(rn f t)v pr(m _ lt)fits)as ih.
 rewrite inst_body in ih;apply(imp_elim _ _ _ ih).
 apply CutRequests.assembled;[exact link0| | | |destruct b;exact(m _ price)|exact(m _ cap)].
 - pose proof(m _ source)as r;rewrite fact_rename in r;exact r.
 - pose proof(m _ depth)as r;unfold Depth.tree in r;rewrite DepthView.row_ren in r;exact r.
 - pose proof(m _ seed)as r;rewrite CutState.stored_ren in r;exact r.
Qed.


Definition obs (b:bool):=RoundLogic.call(Seal.observer b)[Var 0;Var 1;Var 2;Var 3](Planning.board(RoundPath.tailvars 4)).
Lemma obs_small b:bounded(obs b).
Proof. apply RoundLogic.call_bounded;destruct b;[exact ManuscriptFullCutObserver.Schema.bounded_K|exact ManuscriptShiftSchema.Schema.bounded_K]. Qed.
Lemma link b e E c j p y (same:Across.agrees E(Planning.board e)):
 Selected.link(obs b)e c j p y=Selected.link(Seal.observer b)E c j p y.
Proof.
 unfold Selected.link;f_equal;unfold RoundLogic.call at 1;unfold obs;rewrite RoundLogic.call_sub.
 cbn [map subst_term RoundLogic.fields]. apply RoundLogic.call_ext;intro i.
 etransitivity;[apply Planning.applied|symmetry;apply same].
Qed.
Lemma history_move G e s J f (m:mv G J f)(P:derives G(past obs e s)):derives J(past obs(act f e)(rn f s)).
Proof. pose proof(m _ P)as p;unfold past in p;rewrite past_ren in p;exact p. Qed.
Theorem child G (mode:bool) e v s c j y t (D:derives G(CutState.ready Planning.request mode e v s))
 (P:derives G(past obs e s))(sub:derives G(fact(e 2)(Succ(e 1))Tree[c;j]))
 (dep:derives G(DepthView.below(e 3)(e 4)c(v 2)))(step:derives G(Eq(Succ t)s))
 (adapt:CutBranches.port G Planning.request mode e v c j y):derives G(Selected.answer(obs mode) e c j y t).
Proof.
 eapply(Children.open_below _ _ _ _ _ _ dep);intros J f h m lt hr;rewrite Selected.moved.
 pose(d:=CutBranches.moved _ _ _ _ _ _ _ _ m D).
 pose(eq0:=m _ step). pose(last:=right_equality _ _ _ _ eq0(reflexive _ _)).
 pose(low:=CutBranches.smaller _ _ mode _ _ _ _ d lt).
 pose(ht:=ArithmeticDiscreteOrder.reflects _ _ _ (right_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ eq0)low)).
 pose proof(m _ sub)as src;rewrite fact_rename in src.
 exact(call J obs mode(act f e)(rn f s)(rn f c)(rn f j)h(rn f y)(rn f(v 5))(rn f(v 6))(rn f(v 7))(rn f t)
 (history_move _ _ _ _ _ m P)last src hr(CutBranches.seed _ _ _ _ _ _ d)ltac:(destruct mode;exact ht)
 (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ last)(and_right _ _ _(CutBranches.bounds _ _ _ _ _ _ d)))(adapt _ _ _ m lt hr)).
Qed.

Print Assumptions child.
