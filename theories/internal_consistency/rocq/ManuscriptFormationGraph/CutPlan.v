(** These are the only three actions available to primitive syntax adapters.
    Every recursive source in Replay is the actual child in that slot.
    In Selected the first call uses the actual context child, the second the
    original operand from the fixed environment. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutState CutCollect CutEmit CutCredit CutRequests CutBranches RuleGraph CutClause Children.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticDomainSyntax ArithmeticDigitSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation rr e c j:=(fact(e 2)(Succ(e 1))Tree[c;j]).
Definition at_slot xs i:=nth i xs Zero.
Lemma slot_ren xs i f:rn f(at_slot xs i)=at_slot(map(rn f)xs)i.
Proof. unfold at_slot;change Zero with (rn f Zero) at 2;apply eq_sym,map_nth. Qed.
Definition source_children G (e v:env) ps js:=forall i,i<length js->
 (derives G(rr e(at_slot ps i)(at_slot js i))*derives G(DepthView.below(e 3)(e 4)(at_slot ps i)(v 2)))%type.
Lemma children_move G J f e v ps js (m:mv G J f)(rows:source_children G e v ps js):
 source_children J(act f e)(act f v)(map(rn f)ps)(map(rn f)js).
Proof. intros i h;rewrite length_map in h;destruct(rows i h)as [r d];pose proof(m _ r)as X;pose proof(m _ d)as Y.
 rewrite fact_rename in X;cbn[map]in X;rewrite DepthView.below_ren in Y;repeat rewrite <-slot_ren;exact(X,Y). Qed.
Definition selected_port G req (e v:env) p j ctx:=forall J f h,mv G J f->
 derives J(Le(Succ h)(rn f(v 2)))->derives J(Depth.tree(rn f(e 3))(rn f(e 4))(rn f p)h)->
 (CutRequests.seek J req true(act f e)(rn f p)(rn f j)h(rn f ctx)(rn f(v 5))(rn f(v 6))(rn f(v 7))*
 CutBranches.donor_port J req(act f e)(rn f ctx)(rn f(v 3)))%type.
Inductive plan G req (mode:bool)(e v:env)s k (a:env) ps:Type:=
| Base (context_rule:k=RuleGraph.empty \/ k=RuleGraph.extend)
 (same:derives G(Eq(v 6)(v 3)))
| Replay (fresh:env)(t:term)(predecessor:derives G(Eq(Succ t)s))
 (label:derives G(Eq(RuleGraph.label k fresh)(v 3)))(limits:Workspace.small G fresh(e 7))
 (guards:derives G(RuleGraph.guard(e 5)(e 6)k fresh))(checks:derives G(RuleGraph.tests k fresh))
 (ports:forall i j,nth_error(RuleGraph.kids k fresh)i=Some j->
 CutBranches.port G req mode e v(at_slot ps i)(at_slot(RuleGraph.kids k a)i)j)
| Selected (cut:mode=true)(variable:k=RuleGraph.variable)(ctx:term)
 (view:selected_port G req e v(at_slot ps 0)(at_slot(RuleGraph.kids k a)0)ctx).
Theorem execute G req mode e v s k a ps (fund:derives G(CutBranches.setup e))
 (input:derives G(CutState.ready req mode e v s))(prior:derives G(CutRequests.history req e s))
 (rows:source_children G e v ps(RuleGraph.kids k a))(action:plan G req mode e v s k a ps):
 derives G(CutState.answer e(v 3)s).
Proof.
 pose(bounds:=CutBranches.bounds _ _ _ _ _ _ input);pose(cap:=and_right _ _ _ bounds).
 pose(fit:=transitive _ _ _ _ cap(CutBranches.cap_width _ _ fund)).
 destruct action as [kind eq|fresh t prev eq small guards tests ports|cut var ctx adapt].
 - eapply CutState.put;[apply(CutRequests.relabel _ _ _ _ _ _ eq(CutBranches.seed _ _ _ _ _ _ input))| |exact fit].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact(and_left _ _ _ bounds)].
 - eapply(CutRequests.retarget _ _ _ _ _ _ eq(reflexive _ _)fit).
   apply(CutEmit.replay _ _ _ _ _ _ (and_left _ _ _ fund)small(right_equality _ _ _ _ prev(reflexive _ _))cap guards tests).
   intros i j entry.
   assert(ok:i<length(RuleGraph.kids k a)).
   { assert(idx:i<length(RuleGraph.kids k fresh))by(apply nth_error_Some;congruence).
     unfold RuleGraph.kids in idx|-*;rewrite length_map in idx|-*;exact idx. }
   destruct(rows i ok)as [src dep];exact(CutBranches.child_answer _ _ _ _ _ _ _ _ _ _ input prior src dep prev(ports i j entry)).
 - subst mode k;destruct(rows 0 ltac:(cbn;lia))as [src below].
   eapply(Children.open_below _ _ _ _ _ _ below);intros J f h m edge depth;rewrite CutState.answer_ren.
   destruct(adapt J f h m edge depth)as [request donor].
   pose(d:=CutBranches.moved _ _ _ _ _ _ _ _ m input);pose(P:=CutBranches.past_move _ _ _ _ _ _ m prior).
   pose(strict:=CutBranches.smaller _ _ true _ _ _ _ d edge).
   pose proof(m _ fund)as F;rewrite CutBranches.setup_ren in F.
   pose proof(m _ src)as S;rewrite fact_rename in S.
   eapply(CutBranches.donor_from_context _ _ _ _ _ _ _ F d P edge);[|exact donor].
   eapply(CutRequests.call _ _ true _ _ _ _ _ _ _ _ _ _ P strict S depth (CutBranches.seed _ _ _ _ _ _ d));
   [apply reflexive|eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact strict|exact(m _ cap)]|exact request].
Qed.
Print Assumptions execute.
