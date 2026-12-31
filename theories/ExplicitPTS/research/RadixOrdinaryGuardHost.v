From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryJobHost RadixOrdinaryPiSteps.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryDispatchRun RadixOrdinaryDecisionRun RadixOrdinaryDecideNative RadixOrdinaryLift.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition from_decide {U:Set}(g:graph RadixOrdinaryDecide.label unit)(o:term label U):=graft K(fun _:unit=>o)g.
Lemma dec_path {U:Set} g d v h(o:term label U):RadixBackendWire.path RadixOrdinaryDecide.pos RadixOrdinaryDecide.table g d v h->RadixBackendWire.path pos table(from_decide g o)d v(from_decide h o).
Proof. apply(@RadixOrdinaryLift.active _ _ _ _ K(fun _:unit=>o)RadixOrdinaryDecide.pos pos RadixOrdinaryDecide.table table(fun _=>eq_refl)older). Qed.
Lemma dec_word {U:Set} p(o:term label U):sub_term(fun _:unit=>o)(rename K(RadixOrdinaryDecideNative.word p))=word p.
Proof. apply oldword. Qed.
Lemma dec_store {U:Set} t(o:term label U):sub_term(fun _:unit=>o)(rename K(RadixOrdinaryDecideNative.store t))=store t.
Proof. pose proof(@RadixOrdinaryLift.ground _ _ unit U K(fun X=>@RadixOrdinaryDecideNative.store X t)(fun _:unit=>o)(fun X Y f=>@RadixOrdinaryDispatchRun.sstore X Y t f))as H;rewrite H;
 unfold store,RadixOrdinaryDecideNative.store,RadixOrdinaryStageRun.store,RadixOrdinaryExprRun.store,RadixOrdinaryPointRun.store;now rewrite !rename_twice. Qed.
Definition raw_target {U:Set} b:=match b with RadixOrdinaryExprRun.One a=>node(Ord RadixOrdinaryJob.Raw)[@word U(RadixOrdinaryExprRun.raw a)]|RadixOrdinaryExprRun.Two a b=>node(Ord RadixOrdinaryJob.Virtual)[word(RadixOrdinaryExprRun.raw a);word(RadixOrdinaryExprRun.raw b)]end.
Lemma dec_target {U:Set} b(o:term label U):sub_term(fun _:unit=>o)(rename K(RadixOrdinaryDispatchRun.dest b))=raw_target b.
Proof. destruct b as[a|a b];[change(node(Ord RadixOrdinaryJob.Raw)[sub_term(fun _:unit=>o)(rename K(RadixOrdinaryDecideNative.word(RadixOrdinaryExprRun.raw a)))]=node(Ord RadixOrdinaryJob.Raw)[word(RadixOrdinaryExprRun.raw a)])|change(node(Ord RadixOrdinaryJob.Virtual)[sub_term(fun _:unit=>o)(rename K(RadixOrdinaryDecideNative.word(RadixOrdinaryExprRun.raw a)));sub_term(fun _:unit=>o)(rename K(RadixOrdinaryDecideNative.word(RadixOrdinaryExprRun.raw b)))]=node(Ord RadixOrdinaryJob.Virtual)[word(RadixOrdinaryExprRun.raw a);word(RadixOrdinaryExprRun.raw b)])];now rewrite !dec_word. Qed.
Definition start {U:Set} s b synth t z(o:term label U):=equation(node(Ord(RadixOrdinaryJob.Source(RadixOrdinaryDispatchRun.code s)))[word(RadixOrdinaryDispatchRun.first_word s);word(RadixOrdinaryDispatchRun.second_word s)])(node(Ord RadixOrdinaryJob.Start)[raw_target b;store synth;store t;store z;o]).
Definition chosen {U:Set} s b synth t z(o:term label U):=from_decide(RadixOrdinaryDispatchRun.chosen s b synth t z(var tt))o.
Lemma dec_start {U:Set} s b synth t z(o:term label U):from_decide(RadixOrdinaryDispatchRun.start s b synth t z(var tt))o=start s b synth t z o.
Proof. unfold from_decide,graft,RadixOrdinaryDispatchRun.start;cbn [place rename sub_graph sub_term map];rewrite !dec_word,!dec_store,dec_target;reflexivity. Qed.
Lemma dec_end {U:Set} bit synth t z(o:term label U):from_decide(RadixOrdinaryDecideNative.restored bit synth t z(var tt))o=out bit(store synth)(store t)(store z)o.
Proof. unfold from_decide,graft,RadixOrdinaryDecideNative.restored,RadixOrdinaryDecide.out;cbn[place rename sub_graph sub_term map];now rewrite !dec_store. Qed.
Lemma begin_ {U:Set} w f s b synth t z(o:term label U):RadixOrdinaryStageRun.good w f t z s->RadixOrdinaryExprRun.valid w f t z b->exists d,
 RadixBackendWire.path pos table(start s b synth t z o)d d(chosen s b synth t z o) /\ d<=31*w+105*f+242.
Proof. intros Good All;destruct(@RadixOrdinaryDispatchRun.prepared unit w f s b synth t z(var tt)Good All)as[d[P Bound]];pose proof(RadixBackendWire.link P(@RadixOrdinaryDispatchRun.choose unit s b synth t z(var tt)))as Q;
 pose proof(@dec_path U _ _ _ _ o Q)as G;rewrite dec_start in G;exists(d+1);split;[exact G|lia]. Qed.
Lemma completed {U:Set} s b synth t z yes d(o:term label U):RadixBackendWire.path RadixOrdinaryDecide.pos RadixOrdinaryDecide.table(RadixOrdinaryDispatchRun.chosen s b synth t z(var tt))d d(RadixOrdinaryDecideNative.restored yes synth t z(var tt))->
 RadixBackendWire.path pos table(chosen s b synth t z o)d d(out yes(store synth)(store t)(store z)o).
Proof. intro P;pose proof(@dec_path U _ _ _ _ o P)as Q;now rewrite dec_end in Q. Qed.
Print Assumptions begin_.
