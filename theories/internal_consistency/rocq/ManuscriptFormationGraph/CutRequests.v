From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutState CutCollect CutCredit.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDomainSyntax ArithmeticCallArguments.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition fields c j h y frame p A k:=fun i=>nth i[c;j;h;y;frame;p;A;k]Zero.
Definition fit G (e v:env):=forall i,i<8->derives G(Le(v i)(e 0)).
Definition match_frame (req:bool->formula) cut (e:env) frame j y A:=RoundLogic.call(req cut)[frame;j;y;A]e.
Lemma assembled G req cut e c j h y frame p A k s
 (link:derives G(match_frame req cut e frame j y A))
 (source:derives G(fact(e 2)(Succ(e 1))Tree[c;j]))(depth:derives G(Depth.tree(e 3)(e 4)c h))
 (seed:derives G(CutState.stored e A p k))
 (price:derives G(Le(if cut then CutCredit.cut k(e 11)h else CutCredit.weak k h)s))
 (cap:derives G(Le s(e 8))):derives G(CutState.ready req cut e(fields c j h y frame p A k)s).
Proof. destruct cut;exact(and_intro _ _ _ link(and_intro _ _ _ source(and_intro _ _ _ depth(and_intro _ _ _ seed(and_intro _ _ _ price cap))))). Qed.
Lemma relabel G e a b p k (eq:derives G(Eq a b))(row:derives G(CutState.stored e a p k)):derives G(CutState.stored e b p k).
Proof. apply and_intro;[exact(and_left _ _ _ row)|apply and_intro;[|exact(and_right _ _ _(and_right _ _ _ row))]].
 eapply two_equal;[apply eq_reflexivity|exact eq|exact(and_left _ _ _(and_right _ _ _ row))]. Qed.
Lemma retarget G e a b s t (eq:derives G(Eq a b))(le:derives G(Le s t))(room:derives G(Le t(e 5)))(row:derives G(CutState.answer e a s)):derives G(CutState.answer e b t).
Proof. eapply(CutState.take _ _ _ _ _ row);intros J f p k m r h;rewrite CutState.answer_ren.
 exact(CutState.put _ _ _ _ p k(relabel _ _ _ _ _ _ (m _ eq)r)(transitive _ _ _ _ h(m _ le))(m _ room)). Qed.
Definition seek G req mode (e:env) c j h y p A k:=
 forall Z,(forall J f frame,mv G J f->
 let v:=fields(rn f c)(rn f j)(rn f h)(rn f y)frame(rn f p)(rn f A)(rn f k) in
 fit J(act f e)v->derives J(match_frame req mode(act f e)frame(rn f j)(rn f y)(rn f A))->
 derives J(rename_formula f Z))->derives G Z.
Definition history req e s:=past(both 8(CutState.body req))e s.
Lemma call G req (mode:bool) e s c j h y p A k t
 (P:derives G(history req e s))(lt:derives G(Le(Succ t)s))
 (source:derives G(fact(e 2)(Succ(e 1))Tree[c;j]))(depth:derives G(Depth.tree(e 3)(e 4)c h))
 (seed:derives G(CutState.stored e A p k))
 (price:derives G(Le(if mode then CutCredit.cut k(e 11)h else CutCredit.weak k h)t))
 (cap:derives G(Le t(e 8)))(adapter:seek G req mode e c j h y p A k):
 derives G(CutState.answer e y t).
Proof.
 apply adapter;intros J f frame m v fits link;rewrite CutState.answer_ren.
 pose proof(m _ P)as prior;unfold history in prior;rewrite past_ren in prior.
 pose proof(child J 8(CutState.body req)mode(act f e)(rn f s)(rn f t)v prior(m _ lt)fits)as ih.
 rewrite CutState.instantiate in ih;apply(imp_elim _ _ _ ih).
 apply assembled;[exact link| | | | |exact(m _ cap)].
 - pose proof(m _ source)as r;rewrite fact_rename in r;exact r.
 - pose proof(m _ depth)as r;unfold Depth.tree in r;rewrite DepthView.row_ren in r;exact r.
 - pose proof(m _ seed)as r;rewrite CutState.stored_ren in r;exact r.
 - destruct mode;exact(m _ price).
Qed.
