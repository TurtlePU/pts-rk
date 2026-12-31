From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryDecide RadixOrdinaryDecideNative RadixOrdinaryDecisionRun RadixOrdinaryBetaDecision.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryStageRun RadixOrdinaryExprRun RadixOrdinaryLift.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition source:=RadixOrdinaryStageRun.source.
Definition target:=RadixOrdinaryExprRun.expr.
Definition source_expr:=RadixOrdinaryStageRun.src.
Definition width_word:=RadixOrdinaryExprRun.size_word.
Definition first_word:=RadixOrdinaryStageRun.first.
Definition second_word:=RadixOrdinaryStageRun.second.
Definition code:=RadixOrdinaryStageRun.descriptor.
Definition dest {U:Set} b:=rename K(@RadixOrdinaryStageRun.destination U b).
Definition start {U:Set} s b synth t z(o:term label U):=equation(node(ord(RadixOrdinaryJob.Source(code s)))[word(first_word s);word(second_word s)])(node(ord RadixOrdinaryJob.Start)[dest b;store synth;store t;store z;o]).
Definition sized {U:Set} s b synth t z(o:term label U):=let a:=source_expr s in equation(rename K(@RadixOrdinaryStageRun.mode U s b))(node(K(RadixOrdinaryStage.C(RadixOrdinaryStage.Sized(RadixOrdinaryExprRun.known_closed b))))[store synth;store t;store z;rterm a;idterm a;word(width_word a);rterm b;idterm b;word(width_word b);o]).
Lemma sword {U V:Set} p(f:U->term label V):sub_term f(@word U p)=word p.
Proof. unfold word;apply(@RadixOrdinaryLift.ground _ _ _ _ K(fun X=>@RadixOrdinaryStageRun.word X p));intros;apply RadixOrdinaryStageRun.word_g. Qed.
Lemma sstore {U V:Set} t(f:U->term label V):sub_term f(@store U t)=store t.
Proof. unfold store;apply(@RadixOrdinaryLift.ground _ _ _ _ K(fun X=>@RadixOrdinaryStageRun.store X t));intros;apply RadixOrdinaryStageRun.store_g. Qed.
Lemma sdata {U V:Set} a(f:U->term label V):sub_term f(@rterm U a)=rterm a /\sub_term f(@idterm U a)=idterm a.
Proof. split;[unfold rterm;apply(@RadixOrdinaryLift.ground _ _ _ _ K(fun X=>@RadixOrdinaryStageRun.recp X a));intros;apply(proj1(proj2(RadixOrdinaryStageRun.fixed_ _ _)))|unfold idterm;apply(@RadixOrdinaryLift.ground _ _ _ _ K(fun X=>@RadixOrdinaryStageRun.ids X a));intros;apply(proj2(proj2(RadixOrdinaryStageRun.fixed_ _ _)))]. Qed.
Lemma sdest {U V:Set} b(f:U->term label V):sub_term f(@dest U b)=dest b.
Proof. destruct b as[a|a b];[change(node(ord RadixOrdinaryJob.Raw)[sub_term f(word(RadixOrdinaryExprRun.raw a))]=node(ord RadixOrdinaryJob.Raw)[word(RadixOrdinaryExprRun.raw a)])|change(node(ord RadixOrdinaryJob.Virtual)[sub_term f(word(RadixOrdinaryExprRun.raw a));sub_term f(word(RadixOrdinaryExprRun.raw b))]=node(ord RadixOrdinaryJob.Virtual)[word(RadixOrdinaryExprRun.raw a);word(RadixOrdinaryExprRun.raw b)])];now rewrite !sword. Qed.
Lemma smode {U V:Set} s b(f:U->term label V):sub_term f(rename K(@RadixOrdinaryStageRun.mode U s b))=rename K(@RadixOrdinaryStageRun.mode V s b).
Proof. destruct s as[l j a|a b0|a v|a y];try reflexivity.
 - change(node(K(RadixOrdinaryStage.C RadixOrdinaryStage.Shift))[sub_term f(word j)]=node(K(RadixOrdinaryStage.C RadixOrdinaryStage.Shift))[word j]);now rewrite sword.
 - set(one:=RadixOrdinaryExprRun.One v);change(node(K(RadixOrdinaryStage.C RadixOrdinaryStage.Beta))[sub_term f(rterm one);sub_term f(idterm one);sub_term f(word(width_word one))]=node(K(RadixOrdinaryStage.C RadixOrdinaryStage.Beta))[rterm one;idterm one;word(width_word one)]);destruct(@sdata U V one f)as[R I];now rewrite R,I,sword. Qed.
Lemma prepared {U:Set} w f s b synth t z(o:term label U):RadixOrdinaryStageRun.good w f t z s->RadixOrdinaryExprRun.valid w f t z b->exists d,
 RadixBackendWire.path pos table(start s b synth t z o)d d(sized s b synth t z o) /\ d<=31*w+105*f+241.
Proof. intros Good Z;destruct(@RadixOrdinaryStageRun.issue unit w f t z s b(RadixOrdinaryStageRun.store synth)(var tt)Good Z)as[d[P Cst]];
 pose proof(@RadixOrdinaryLift.active _ _ _ _ K(fun _:unit=>o)RadixOrdinaryStage.pos pos RadixOrdinaryStage.table table(fun _=>eq_refl)older _ _ _ _ P)as Run;
 unfold graft,RadixOrdinaryStageRun.begin_,RadixOrdinaryStageRun.judged in Run;cbn [place rename sub_graph sub_term map RadixOrdinaryStage.c]in Run;
 pose proof(@sword unit U)as W;pose proof(@sstore unit U)as M;pose proof(@sdest unit U)as D;unfold word in W;unfold store in M;unfold dest in D;
 destruct(@sdata unit U(source_expr s)(fun _:unit=>o))as[R I];destruct(@sdata unit U b(fun _:unit=>o))as[Q J];unfold rterm,source_expr in R,Q;unfold idterm,source_expr in I,J;
 unfold RadixOrdinaryStageRun.sizeword in Run;rewrite !M,!W,D,smode,R,Q,I,J in Run;exists d;auto. Qed.
Definition chosen {U:Set} s b synth t z(o:term label U):=let a:=source_expr s in let p:=width_word a in let q:=width_word b in let sr:=RadixOrdinaryExprRun.material a in let dr:=RadixOrdinaryExprRun.material b in let fin:=end_ t z o in
 match s with RadixOrdinaryStageRun.Weaken _ j _=>if RadixOrdinaryExprRun.known_closed b then clear[word j;packet sr;word p;packet dr;word q](idterm a)(c FastLeft[idterm b;store synth;fin])else ready(Some j)sr dr p q synth fin[idterm a;idterm b]
 |RadixOrdinaryStageRun.Erase _ _=>if RadixOrdinaryStageRun.pair b then ready None sr dr p q synth fin[idterm a;idterm b]else clear[packet sr;word p;packet dr;word q](idterm a)(c FastLeft[idterm b;store synth;fin])
 |RadixOrdinaryStageRun.Product _ _=>if RadixOrdinaryStageRun.pair b then ready None sr dr p q synth fin[idterm a;idterm b]else clear[packet sr;word p;idterm b;word q](c PiTask[idterm a;packet dr;store synth;store t;store z;o])(c CheckPi[])
 |RadixOrdinaryStageRun.Substitute _ v=>let value:=RadixOrdinaryExprRun.One v in beta_ready sr(RadixOrdinaryExprRun.material value)dr p(width_word value)q synth fin[idterm value;idterm a;idterm b]end.
Lemma choose {U:Set} s b synth t z(o:term label U):RadixBackendWire.path pos table(sized s b synth t z o)1 1(chosen s b synth t z o).
Proof. destruct s as[l j a|a y|a v|a y],b as[q|q r];
 cbn [chosen RadixOrdinaryStageRun.pair RadixOrdinaryExprRun.known_closed];
 repeat match goal with |-context[if RadixOrdinaryExprRun.closed ?r then _ else _]=>destruct(RadixOrdinaryExprRun.closed r)eqn:Cl end;
 unfold sized;cbv zeta;apply RadixBackendWire.one,RadixBackendWire.firing;
 cbn -[RadixOrdinaryStageRun.word RadixOrdinaryStageRun.store RadixOrdinaryStageRun.recp RadixOrdinaryStageRun.ids RadixOrdinaryStageRun.sizeword RadixOrdinaryExprRun.closed];
 try rewrite Cl;try fold(@rterm U(RadixOrdinaryExprRun.One v));repeat rewrite written;reflexivity. Qed.
Print Assumptions prepared.
