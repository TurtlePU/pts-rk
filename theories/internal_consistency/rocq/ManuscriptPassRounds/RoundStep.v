(** A concrete successor in the descending run. The outgoing tuple contains
    exactly the service, pass table, outputs and count produced by that pass. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticOrderDifference ArithmeticCallBounds ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticBoundedDigitSubstitution ArithmeticDomainSyntax.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFixedPass Require Resources Allocation.
From ManuscriptPassRounds Require Export RoundRows.
From ManuscriptPassRounds Require RoundBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Opaque Resources.service Resources.store.
Definition next_row e i x y:=And(edge e i x y)(live e(Succ i)y).
Definition next_template:=next_row(tailvars 3)(Var 1)(Var 2)(Var 0).
Definition offer (e:env)i x:=locals 1(e 1)next_template[i;x]e.
Lemma next_exact e i x y:RoundLogic.call next_template[y;i;x]e=next_row e i x y.
Proof. unfold RoundLogic.call,next_template,next_row,edge,live;cbn [subst_formula];rewrite !locals_sub;reflexivity. Qed.
Lemma offer_ren e i x f:rename_formula f(offer e i x)=offer(mapped(rn f)e)(rn f i)(rn f x).
Proof. unfold offer;rewrite locals_ren;reflexivity. Qed.
Lemma live_fields_ren e i x a f:rename_formula f(live_fields e i x a)=live_fields(mapped(rn f)e)(rn f i)(rn f x)(mapped(rn f)a).
Proof. unfold live_fields,source;cbn [rename_formula];rewrite record_ren,Allocation.old_ren,!RawViews.sc_ren,selected_ren;reflexivity. Qed.
Lemma frame_ren e f:rename_formula f(frame e)=frame(mapped(rn f)e).
Proof. unfold frame,max_code;cbn [rename_formula];rewrite valid_ren,index_ren,record_ren;reflexivity. Qed.
Lemma grows G w:derives G(Le w(Resources.service w)).
Proof. eapply transitive;[apply Resources.room|].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,Workspace.successor_room_at|].
 eapply transitive;[apply (ArithmeticTermTowerBounds.increasing 256)|apply Workspace.priced].
Qed.
Definition after (a t:env) v:=fields [Resources.service(a 0);t 0;t 2;t 3;t 1;t 4;v] Var.
Definition both (a b:env) r:=fields(front 6 a++front 6 b++[r])Var.
Lemma emit G e i x a r v t (F:derives G(frame e))(P:derives G(live_fields e i x a))
 (ba:forall j,j<7->derives G(Le(a j)(pool e)))(balance:derives G(Eq(e 0)(Add(Succ i)r)))
 (next:derives G(selected e(Succ i)v))(vb:derives G(Le v(e 10)))(space:derives G(Le(Resources.service(a 0))v))
 (bt:forall j,j<5->derives G(Le(t j)v))
 (rows:derives G(RoundTransition.actual(a 0)(e 5)(Add(e 8)r)(a 2)(a 3)(t 0)(t 1)(t 2)(t 3)(t 4))):
 derives G(offer e i x).
Proof.
 pose(b:=after a t v).
 assert(bv:derives G(Le v(pool e))) by (eapply transitive;[exact vb|apply ArithmeticAdditionCancellation.extend_right]).
 assert(bb:forall j,j<7->derives G(Le(b j)(pool e))).
 { intros [|[|[|[|[|[|[|j]]]]]]] hj;try lia;[exact(transitive _ _ _ _ space bv)| | | | | |exact bv].
   all: eapply transitive;[apply bt;lia|exact bv]. }
 pose(src:=and_left _ _ _ (and_right _ _ _ P)).
 pose(rest:=and_right _ _ _ (and_right _ _ _ P)).
 pose(cap:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ F))).
 pose(remaining:=RoundSlot.strict_degree _ _ _ _ _ _ balance cap).
 assert(br:derives G(Le r(pool e))).
 { eapply transitive;[apply ArithmeticDigitBounds.extend_left|].
   eapply transitive;[exact remaining|eapply transitive;[exact(and_left _ _ _ rest)|apply ba;lia]]. }
 pose(y:=record_code b).
 apply(introduce _ 1 _ next_template [i;x] e (fun _=>y)).
 - intros j _;eapply right_equality;[apply symmetry;exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ F)))|].
   apply record_bound;intros;apply bb;lia.
 - change (derives G(RoundLogic.call next_template[y;i;x]e));rewrite next_exact;apply and_intro.
   + apply(put_edge _ _ _ _ _ (both a b r)).
     * intros [|[|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]]] hj;try lia;
       first [exact br|apply (ba 0);lia|apply (ba 1);lia|apply (ba 2);lia|apply (ba 3);lia|apply (ba 4);lia|apply (ba 5);lia|
       apply (bb 0);lia|apply (bb 1);lia|apply (bb 2);lia|apply (bb 3);lia|apply (bb 4);lia|apply (bb 5);lia].
     * apply and_intro;[exact(and_left _ _ _ P)|apply and_intro;[apply eq_reflexivity|apply and_intro;[exact balance|]]].
       apply and_intro;[apply eq_reflexivity|apply and_intro;[exact src|exact rows]].
   + apply(put_live _ _ _ _ b bb);apply and_intro;[apply eq_reflexivity|apply and_intro].
     * pose(install:=and_left _ _ _ rows);pose(data:=and_right _ _ _ (and_right _ _ _ rows)).
       apply and_intro;[exact(and_left _ _ _ install)|apply and_intro;[exact(and_left _ _ _ data)|exact(and_left _ _ _ (and_right _ _ _ data))]].
     * apply and_intro;[eapply transitive;[exact(and_left _ _ _ rest)|apply grows]|apply and_intro;assumption].
Qed.
Lemma at_digit G e i x a r v (F:derives G(frame e))(P:derives G(live_fields e i x a))
 (ba:forall j,j<7->derives G(Le(a j)(pool e)))(I:derives G(Le(Succ i)(e 0)))(balance:derives G(Eq(e 0)(Add(Succ i)r)))
 (next:derives G(selected e(Succ i)v))(vb:derives G(Le v(e 10))):derives G(offer e i x).
Proof.
 pose(fr:=and_right _ _ _ F). pose(rest:=and_right _ _ _ (and_right _ _ _ P)).
 pose(cap:=and_left _ _ _ (and_right _ _ _ fr)).
 pose(source:=and_left _ _ _ (and_right _ _ _ P)).
 pose(window:=RoundSlot.budgets _ _ _ _ _ _ (and_left _ _ _ F)(and_left _ _ _ fr) I
   (and_left _ _ _ (and_right _ _ _ rest)) next (and_right _ _ _ (and_right _ _ _ rest))).
 assert(input:derives G(Allocation.input(a 0)(a 1)(Add(e 8)r)(e 5)(a 2)(a 3))).
 { apply and_intro;[eapply transitive;[exact(RoundSlot.strict_degree _ _ _ _ _ _ balance cap)|exact(and_left _ _ _ rest)]|exact source]. }
 pose(row:=RoundTransition.construct _ _ _ _ _ _ _ _ input (and_left _ _ _ window)(and_right _ _ _ window)).
 eapply(RoundTransition.read _ _ _ _ _ _ _ _ row);intros J f m t bt actual;rewrite offer_ren.
 pose proof(m _ F)as f0;rewrite frame_ren in f0. pose proof(m _ P)as p;rewrite live_fields_ren in p.
 pose proof(m _ next)as n;rewrite selected_ren in n.
 pose proof(m _ (and_left _ _ _ window))as w;cbn [rename_formula] in w;rewrite (Resources.service_ren (a 0) f) in w.
 eapply(emit _ (mapped(rn f)e) _ _ (mapped(rn f)a)(rn f r) _ t f0 p);
 [intros j hj;exact(m _ (ba j hj))|exact(m _ balance)|exact n|exact(m _ vb)|exact w|exact bt|exact actual].
Qed.
Lemma at_remaining G e i x a r (F:derives G(frame e))(P:derives G(live_fields e i x a))
 (ba:forall j,j<7->derives G(Le(a j)(pool e)))(I:derives G(Le(Succ i)(e 0)))(balance:derives G(Eq(e 0)(Add(Succ i)r))):
 derives G(offer e i x).
Proof.
 pose(room:=transitive _ _ _ _ (index_mono _ _ _ _ I)(and_left _ _ _ (and_right _ _ _ F))).
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ _ _ (and_left _ _ _ F) room);intros J f v m vb next;rewrite offer_ren.
 pose proof(m _ F)as f0;rewrite frame_ren in f0. pose proof(m _ P)as p;rewrite live_fields_ren in p.
 rewrite index_ren in next.
 eapply(at_digit _ (mapped(rn f)e) _ _ (mapped(rn f)a)(rn f r) v f0 p);
 [intros j hj;exact(m _ (ba j hj))|exact(m _ I)|exact(m _ balance)|exact next|exact vb].
Qed.
Lemma at_state G e i x a (F:derives G(frame e))(P:derives G(live_fields e i x a))
 (ba:forall j,j<7->derives G(Le(a j)(pool e)))(I:derives G(Le(Succ i)(e 0))):derives G(offer e i x).
Proof.
 eapply ex_elim;[exact(ArithmeticOrderDifference.total _ _ _ I)|];unfold shift_formula;rewrite offer_ren.
 match goal with |-derives (?A::_) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A) end.
 pose proof(m _ F)as f0;rewrite frame_ren in f0. pose proof(m _ P)as p;rewrite live_fields_ren in p.
 eapply(at_remaining _ (mapped shift_term e) _ _ (mapped shift_term a)(Var 0) f0 p);
 [intros j hj;exact(m _ (ba j hj))|exact(m _ I)|eapply and_right,here].
Qed.
Definition frame_code:=frame Var.
Lemma frame_call e:RoundLogic.call frame_code []e=frame e.
Proof. unfold RoundLogic.call,frame_code;rewrite frame_sub;reflexivity. Qed.
Theorem available G e i x (F:derives G(frame e))(I:derives G(Le(Succ i)(e 0)))(L:derives G(live e i x)):derives G(offer e i x).
Proof. eapply(read_live _ _ _ _ _ L);intros J f m a ba p;rewrite offer_ren.
 pose proof(m _ F)as fr;rewrite frame_ren in fr;exact(at_state _ _ _ _ _ fr p ba (m _ I)).
Qed.
Theorem rule:step_rule frame_code edge_code live_code.
Proof. intros G e i x Z F I L go;rewrite frame_call in F;rewrite live_call in L.
 eapply(eliminate _ 1 _ next_template [i;x] e _ (available _ _ _ _ F I L));intros J f m t B out.
 change (derives J(RoundLogic.call next_template[t 0;rn f i;rn f x](mapped(rn f)e))) in out;rewrite next_exact in out.
 eapply(go _ _ m (t 0)(B 0 ltac:(lia)));[rewrite edge_call;exact(and_left _ _ _ out)|rewrite live_call;exact(and_right _ _ _ out)].
Qed.
