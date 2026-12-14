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

From ManuscriptShiftInduction Require Selected.
Local Abbreviation answer := Selected.answer.

(** One bounded history contains both modes. The cut rate includes the actual
    measured height of the operand in the fixed original checker. *)
Definition body (K:bool->formula) (b:bool):=Imp(CutState.ready Frame.rel b(fun i=>Var(9+i))Var(Var 8))
 (answer (K b)(fun i=>Var(9+i))(Var 0)(Var 1)(Var 3)(Var 8)).
Lemma inst_body K b e v s:instance 8(body K)b e s v=
 Imp(CutState.ready Frame.rel b e v s)(answer (K b) e(v 0)(v 1)(v 3)s).
Proof.
 unfold body,instance;cbn[subst_formula];rewrite Selected.applied.
 unfold CutState.ready,Depth.tree,Depth.row;cbn[subst_formula];rewrite RoundLogic.call_sub,!fact_subst,CutState.stored_sub;destruct b;reflexivity.
Qed.
Lemma bounded_body K b (bk:forall b,bounded (K b)):bounded(body K b).
Proof. unfold body;apply bounded_imp;[|apply Selected.small,bk].
 pose proof(CutState.bounded_body Frame.rel (CutCodomain.bounded_relation _ Frame.bounded_opened) b)as H;inversion H;assumption.
Qed.
Definition past K e s:=BoundedWalk.past(both 8(body K))e s.
Lemma call G K (b:bool) e s c j h y p A k t
 (P:derives G(past K e s))(lt:le G(Succ t)s)
 (source:derives G(fact(e 2)(Succ(e 1))Tree[c;j]))(depth:derives G(Depth.tree(e 3)(e 4)c h))
 (seed:derives G(CutState.stored e A p k))(price:le G(if b then CutCredit.cut k(e 11)h else CutCredit.weak k h)t)(cap:le G t(e 8))
 (port:CutRequests.seek G Frame.rel b e c j h y p A k):derives G(answer (K b) e c j y t).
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
Print Assumptions call.
