(** Every physical site uses the same service, receiver and pass history.
    The decreasing induction index affects only the choice of recursive row. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerFacts
 ArithmeticOrderDeductions ArithmeticEquality ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermNodesBounds
 ArithmeticWorkerBodySortSupport ArithmeticSourceModelWitnesses ArithmeticCheckerProgram.
From ManuscriptObservationCost Require BoundedWalk.
From ManuscriptArithmeticPass Require Import RawViews PassRows Packets PassStep PassExistenceStep Workspace DegreeProgram.
From ManuscriptPassSize Require PassSpace.
From ManuscriptFixedPass Require Import FixedLayer Resources Reclaim Measures MeasureViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Definition answer (e:env) n s h:=packet(store(e 0))(e 6)(small(e 0))(e 3)n Tree[e 1;s;h].
Lemma answer_ren e n s h f:rename_formula f(answer e n s h)=answer(map_env f e)(rn f n)(rn f s)(rn f h).
Proof. unfold answer,map_env;rewrite packet_ren,store_ren,small_ren;reflexivity. Qed.
Lemma shrink G e n s h (F:derives G(ready e))(S:derives G(sc(e 0)(e 2)n s))(L:derives G(sc(e 0)(e 2)n h))
 (P:derives G(PassStep.result(frame e)n(e 1)s h)):derives G(answer e n s h).
Proof.
 change (derives G(packet(store(e 0))(e 6)(service(e 0))(e 5)n Tree[e 1;s;h])) in P.
 eapply(open_packet _ _ _ _ _ _ _ _ _ P);intros J f m x y c row X Y C.
 rewrite answer_ren;rewrite store_ren in row;rewrite service_ren in X,Y.
 pose(E:=map_env f e).
 pose proof(m _ F)as FF;rewrite ready_ren in FF.
 pose proof(m _ S)as SS;rewrite sc_ren in SS. pose proof(m _ L)as LL;rewrite sc_ren in LL.
 pose(mm:=measures_at _ E FF).
 assert(seed_room:derives J(Reclaim.seed_room(meter E)(E 0))).
 { apply and_intro;apply ArithmeticAdditionCancellation.extend_right. }
 assert(out:forall tag,derives J(Le(choose tag x y)(PassSpace.ceiling(E 0)))).
 { intro tag; eapply (Reclaim.code J (meter E)(E 0)(E 2) tag (E 1)(rn f s)(rn f h)x y c(rn f n));
   [reflexivity|exact mm|part FF|exact seed_room|destruct tag;assumption|exact row|destruct tag;assumption]. }
 apply(FixedLayer.return_outputs J (frame E)(physical(E 0))(rn f n)(E 1)(rn f s)(rn f h)x y c).
 - exact(layer_at _ _ FF).
 - apply reflexive.
 - eapply transitive;[exact(field _ _ _ _ _ 0 SS)|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[exact(field _ _ _ _ _ 1 SS)|apply Resources.room].
 - eapply transitive;[exact(out true)|apply ArithmeticDigitBounds.extend_left].
 - eapply transitive;[exact(out false)|apply ArithmeticDigitBounds.extend_left].
 - exact row.
 - exact X.
 - exact Y.
Qed.
Definition task (e:env) n s h:=Imp(sc(e 0)(e 2)n s)(Imp(sc(e 0)(e 2)n h)(answer e n s h)).
Definition schema (_:bool):=task(fun j=>Var(3+j))(Var 0)(Var 2)(Var 1).
Lemma instance_at t e s v:BoundedWalk.instance 2 schema t e s v=task e(v 0)s(v 1).
Proof.
 unfold BoundedWalk.instance,schema,task,sc,answer;cbn [subst_formula];rewrite !fact_subst,packet_sub,store_sub,small_sub;reflexivity.
Qed.
Definition past:=BoundedWalk.past(BoundedWalk.both 2 schema).
Lemma previous G e root n s h (H:derives G(past e root))(B:derives G(Le(Succ s)root))
 (S:derives G(sc(e 0)(e 2)n s))(L:derives G(sc(e 0)(e 2)n h)):derives G(answer e n s h).
Proof.
 pose(v:=fun j=>nth j [n;h] Zero).
 assert(R:forall j,j<2->derives G(Le(v j)(e 0))).
 { intros [|[|j]] cap;[exact(field _ _ _ _ _ 0 S)|exact(field _ _ _ _ _ 1 L)|lia]. }
 pose proof(BoundedWalk.child G 2 schema true e root s v H B R)as T;rewrite instance_at in T;
 exact(imp_elim _ _ _ (imp_elim _ _ _ T S) L).
Qed.
Lemma advance G e s n h (F:derives G(ready e))(H:derives G(past e s))
 (S:derives G(sc(e 0)(e 2)n s))(L:derives G(sc(e 0)(e 2)n h)):derives G(answer e n s h).
Proof.
 apply shrink;[exact F|exact S|exact L|].
 eapply(PassExistenceStep.step G(frame e)(e 0)(e 2)n(e 1)s h (layer_at _ _ F));
 [part F|apply Resources.room|part F|exact S|exact L|].
 intros J f m k x y X Y sm.
 change (derives J(packet(rn f(store(e 0)))(rn f(e 6))(rn f(small(e 0)))(rn f(e 3))k Tree[rn f(e 1);x;y])).
 rewrite store_ren,small_ren.
 pose proof(m _ H)as hh;unfold past in hh;rewrite BoundedWalk.past_ren in hh.
 exact(previous J (map_env f e) _ k x y hh sm X Y).
Qed.
Theorem run G e n s h (F:derives G(ready e))
 (S:derives G(sc(e 0)(e 2)n s))(L:derives G(sc(e 0)(e 2)n h)):derives G(answer e n s h).
Proof.
 assert(sm:forall t,bounded(schema t))by(intro;unfold schema,task;apply bounded_imp;[apply fact_bounded|
 apply bounded_imp;[apply fact_bounded|apply packet_bounded]]).
 assert(A:forall J E root t,derives J(subst_formula E(ready Var))->derives J(past E root)->
   derives J(BoundedWalk.instance 2 schema t E root Var)).
 { intros J E root t M I;rewrite instance_at;rewrite actual in M.
   apply imp_intro,imp_intro;apply advance;[do 2 apply under;exact M|do 2 apply under;exact I|apply under,here|apply here]. }
 pose proof(BoundedWalk.all 2 schema (ready Var) sm A G e ltac:(rewrite actual;exact F))as D.
 pose proof(all_elim _ _ s D)as R;rewrite BoundedWalk.prop_inst in R.
 pose(v:=fun j=>nth j [n;h] Zero).
 assert(B:forall j,j<2->derives G(Le(v j)(e 0))).
 { intros [|[|j]] cap;[exact(field _ _ _ _ _ 0 S)|exact(field _ _ _ _ _ 1 L)|lia]. }
 pose proof(BoundedWalk.read _ _ _ true e s v R B)as T;rewrite instance_at in T;
 exact(imp_elim _ _ _ (imp_elim _ _ _ T S) L).
Qed.
Print Assumptions run.
