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

(** K has four distinguished fields: original key and judgment, then
    transformed key and judgment. The rest are the fixed receiver banks.
    Only original typing judgments require evidence on the two taggers. *)
Definition link K e c j p y:=Imp(TagPackets.typed j)(RoundLogic.call K[c;j;p;y]e).
Lemma link_sub K e c j p y f:subst_formula f(link K e c j p y)=
 link K(RoundLogic.mapped(st f)e)(st f c)(st f j)(st f p)(st f y).
Proof. unfold link;cbn [subst_formula];rewrite TagPackets.typed_sub,RoundLogic.call_sub;reflexivity. Qed.
Lemma link_ren K e c j p y f:rename_formula f(link K e c j p y)=link K(act f e)(rn f c)(rn f j)(rn f p)(rn f y).
Proof. unfold link;cbn [rename_formula];rewrite TagPackets.typed_ren,RoundLogic.call_ren;reflexivity. Qed.
Definition fields K e c j y s p h:=And(CutState.out_body e y s p h)(link K e c j p y).
Definition template K:=fields K(fun i=>Var(6+i))(Var 2)(Var 3)(Var 4)(Var 5)(Var 0)(Var 1).
Definition answer K e c j y s:=RoundLogic.locals 2(e 5)(template K)[c;j;y;s]e.
Lemma literal K e c j y s w:RoundLogic.call(template K)(RoundLogic.front 2 w++[c;j;y;s])e=
 fields K e c j y s(w 0)(w 1).
Proof. unfold RoundLogic.call at 1;unfold template,fields,CutState.out_body;cbn[subst_formula];rewrite CutState.stored_sub,link_sub;reflexivity. Qed.
Lemma applied K e c j y s f:subst_formula f(answer K e c j y s)=answer K(RoundLogic.mapped(st f)e)(st f c)(st f j)(st f y)(st f s).
Proof. unfold answer;rewrite RoundLogic.locals_sub;reflexivity. Qed.
Lemma moved K e c j y s f:rename_formula f(answer K e c j y s)=answer K(act f e)(rn f c)(rn f j)(rn f y)(rn f s).
Proof. unfold answer;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Lemma small K e c j y s (bk:bounded K):bounded(answer K e c j y s).
Proof. apply RoundLogic.locals_bounded;unfold template,fields,CutState.out_body,CutState.stored,Depth.tree,Depth.row,link,TagPackets.typed;
 repeat first[apply RoundLogic.call_bounded,bk|apply bounded_and|apply bounded_imp|apply fact_bounded|apply bounded_ex|constructor]. Qed.
Theorem put G K e c j y s p h (stored:derives G(CutState.stored e y p h))(paid:le G h s)(room:le G s(e 5))
 (wire:derives G(link K e c j p y)):derives G(answer K e c j y s).
Proof.
 pose(w:=fun i=>match i with 0=>p|_=>h end).
 apply(RoundLogic.introduce G 2 _ _ _ _ w).
 - intros [|[|i]] n;try lia;[exact(Workspace.field _ _ _ _ _ 0(and_left _ _ _(and_right _ _ _ stored)))|exact(transitive _ _ _ _ paid room)].
 - rewrite literal;exact(and_intro _ _ _ (and_intro _ _ _ stored paid)wire).
Qed.
Theorem read G K e c j y s Z (got:derives G(answer K e c j y s))
 (use:forall J f p h,mv G J f->derives J(CutState.stored(act f e)(rn f y)p h)->le J h(rn f s)->
 derives J(link K(act f e)(rn f c)(rn f j)p(rn f y))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 2 _ _ _ _ _ got);intros J f m w bs x;cbn[map]in x;rewrite literal in x;
 pose(L:=and_left _ _ _ x);exact(use _ _ _ _ m(and_left _ _ _ L)(and_right _ _ _ L)(and_right _ _ _ x)). Qed.
Definition body K (_:bool):=Imp(CutState.ready Frame.rel false(fun i=>Var(9+i))Var(Var 8))
 (answer K(fun i=>Var(9+i))(Var 0)(Var 1)(Var 3)(Var 8)).
Lemma inst_body K b e v s:instance 8(body K)b e s v=
 Imp(CutState.ready Frame.rel false e v s)(answer K e(v 0)(v 1)(v 3)s).
Proof.
 unfold body,instance;cbn[subst_formula];rewrite applied.
 unfold CutState.ready,Depth.tree,Depth.row;cbn[subst_formula];rewrite RoundLogic.call_sub,!fact_subst,CutState.stored_sub;reflexivity.
Qed.
Lemma bounded_body K b (bk:bounded K):bounded(body K b).
Proof. unfold body;apply bounded_imp;[|apply small,bk].
 pose proof(CutState.bounded_body Frame.rel (CutCodomain.bounded_relation _ Frame.bounded_opened) false)as H;inversion H;assumption.
Qed.
Definition past K e s:=BoundedWalk.past(both 8(body K))e s.
Lemma call G K e s c j h y p A k t
 (P:derives G(past K e s))(lt:le G(Succ t)s)
 (source:derives G(fact(e 2)(Succ(e 1))Tree[c;j]))(depth:derives G(Depth.tree(e 3)(e 4)c h))
 (seed:derives G(CutState.stored e A p k))(price:le G(CutCredit.weak k h)t)(cap:le G t(e 8))
 (port:CutRequests.seek G Frame.rel false e c j h y p A k):derives G(answer K e c j y t).
Proof.
 apply port;intros J f tape m v fits link0;rewrite moved.
 pose proof(m _ P)as pr;unfold past in pr;rewrite past_ren in pr.
 pose proof(BoundedWalk.child J 8(body K)false(act f e)(rn f s)(rn f t)v pr(m _ lt)fits)as ih.
 rewrite inst_body in ih;apply(imp_elim _ _ _ ih).
 apply CutRequests.assembled;[exact link0| | | |exact(m _ price)|exact(m _ cap)].
 - pose proof(m _ source)as r;rewrite fact_rename in r;exact r.
 - pose proof(m _ depth)as r;unfold Depth.tree in r;rewrite DepthView.row_ren in r;exact r.
 - pose proof(m _ seed)as r;rewrite CutState.stored_ren in r;exact r.
Qed.
