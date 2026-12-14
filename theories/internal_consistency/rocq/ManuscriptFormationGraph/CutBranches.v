(** Primitive branch deductions. A selected variable runs weakening on the
    fixed original operand with the recursively written context as its seed. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutState CutCollect CutCredit CutEmit CutRequests Children.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticAdditionCancellation
 ArithmeticDomainSyntax ArithmeticHornModelSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation rr e c j:=(fact(e 2)(Succ(e 1))Tree[c;j]).
Definition setup (e:env):=And(CutCollect.available e)(And(model(e 1)(e 2)(Succ(e 1)))
 (And(rr e(e 9)(e 10))(Depth.tree(e 3)(e 4)(e 9)(e 11)))).
Lemma setup_sub e l:subst_formula l(setup e)=setup(fun i=>subst_term l(e i)).
Proof. unfold setup,Depth.tree,Depth.row;cbn[subst_formula];rewrite CutCollect.available_sub,ArithmeticHornModelSubstitution.original_model_subst,!fact_subst;reflexivity. Qed.
Lemma setup_ren e f:rename_formula f(setup e)=setup(act f e).
Proof. unfold setup,Depth.tree,Depth.row;cbn[rename_formula];rewrite CutCollect.available_ren,model_rename,!fact_rename;reflexivity. Qed.
Definition seed G req mode e v s (D:derives G(CutState.ready req mode e v s)):=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ D))).
Definition bounds G req mode e v s (D:derives G(CutState.ready req mode e v s)):=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ D))).
Definition cap_width G e (F:derives G(setup e)):=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_left _ _ _ F))))).
Definition moved G J f e req mode v s (m:mv G J f)(D:derives G(CutState.ready req mode e v s)):derives J(CutState.ready req mode(act f e)(act f v)(rn f s)).
Proof. pose proof(m _ D)as r;rewrite CutState.ready_ren in r;exact r. Qed.
Definition past_move G J f e req s (m:mv G J f)(P:derives G(CutRequests.history req e s)):derives J(CutRequests.history req(act f e)(rn f s)).
Proof. pose proof(m _ P)as r;unfold CutRequests.history in *;rewrite past_ren in r;exact r. Qed.
Definition child_charge (mode:bool) (e v:env) h:=if mode then CutCredit.cut(v 7)(e 11)h else CutCredit.weak(v 7)h.
Lemma smaller G req mode e v s h (D:derives G(CutState.ready req mode e v s))(edge:derives G(Le(Succ h)(v 2))):
 derives G(Le(Succ(child_charge mode e v h))s).
Proof. eapply transitive;[|exact(and_left _ _ _(bounds _ _ _ _ _ _ D))].
 destruct mode;[apply CutCredit.descend|apply CutCredit.weaken];exact edge. Qed.
Definition port G req mode (e v:env) c j y:=forall J f h,mv G J f->
 derives J(Le(Succ h)(rn f(v 2)))->derives J(Depth.tree(rn f(e 3))(rn f(e 4))(rn f c)h)->
 CutRequests.seek J req mode(act f e)(rn f c)(rn f j)h(rn f y)(rn f(v 5))(rn f(v 6))(rn f(v 7)).
Lemma child_answer G req mode e v s c j y t (D:derives G(CutState.ready req mode e v s))
 (P:derives G(CutRequests.history req e s))(sub:derives G(rr e c j))
 (dep:derives G(DepthView.below(e 3)(e 4)c(v 2)))(step:derives G(Eq(Succ t)s))(adapt:port G req mode e v c j y):
 derives G(CutState.answer e y t).
Proof.
 eapply(Children.open_below _ _ _ _ _ _ dep);intros J f h m lt hr;rewrite CutState.answer_ren.
 pose(d:=moved _ _ _ _ _ _ _ _ m D).
 pose(eq0:=m _ step). pose(last:=right_equality _ _ _ _ eq0(reflexive _ _)).
 pose(low:=smaller _ _ _ _ _ _ _ d lt).
 pose(ht:=ArithmeticDiscreteOrder.reflects _ _ _ (right_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ eq0)low)).
 pose proof(m _ sub)as src;rewrite fact_rename in src.
 eapply(CutRequests.call J req mode (act f e) (rn f s) (rn f c) (rn f j) h (rn f y) (rn f(v 5)) (rn f(v 6)) (rn f(v 7)) (rn f t) (past_move _ _ _ _ _ _ m P)last src hr (seed _ _ _ _ _ _ d));
 [destruct mode;exact ht| |exact(adapt _ _ _ m lt hr)].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact last|exact(and_right _ _ _(bounds _ _ _ _ _ _ d))].
Qed.
Definition donor_port G req (e:env) ctx y:=forall J f p k,mv G J f->
 derives J(CutState.stored(act f e)(rn f ctx)p k)->
 derives J(Le k(rn f(e 5)))->
 CutRequests.seek J req false(act f e)(rn f(e 9))(rn f(e 10))(rn f(e 11))(rn f y)p(rn f ctx)k.
Lemma donor_from_context G req e v s h ctx (F:derives G(setup e))(D:derives G(CutState.ready req true e v s))
 (P:derives G(CutRequests.history req e s))(lt:derives G(Le(Succ h)(v 2)))
 (context:derives G(CutState.answer e ctx(CutCredit.cut(v 7)(e 11)h)))(adapt:donor_port G req e ctx(v 3)):
 derives G(CutState.answer e(v 3)s).
Proof.
 eapply(CutState.take _ _ _ _ _ context);intros J f p k m row b;rewrite CutState.answer_ren.
 pose proof(m _ F)as M;rewrite setup_ren in M;pose(src:=and_right _ _ _(and_right _ _ _ M)).
 pose(d:=moved _ _ _ _ _ _ _ _ m D);pose(bound:=bounds _ _ _ _ _ _ d).
 pose(strict:=transitive _ _ _ _ (CutCredit.donor _ _ _ _ _ _ (m _ lt)b)(and_left _ _ _ bound)).
 pose(le:=ArithmeticCallBounds.forget_successor _ _ _ strict).
 pose(height_room:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right J k (rn f(e 11)))
  (transitive _ _ _ _ le (transitive _ _ _ _ (and_right _ _ _ bound)(cap_width _ _ M)))).
 pose(w:=CutRequests.call J req false(act f e) _ _ _ _ _ _ _ _ _ (past_move _ _ _ _ _ _ m P)strict
  (and_left _ _ _ src)(and_right _ _ _ src)row(reflexive _ _)(transitive _ _ _ _ le(and_right _ _ _ bound))(adapt J f p k m row height_room)).
 exact(CutRequests.retarget _ _ _ _ _ _ (eq_reflexivity _ _)le(transitive _ _ _ _ (and_right _ _ _ bound)(cap_width _ _ M))w).
Qed.
Print Assumptions child_answer.
Print Assumptions donor_from_context.
