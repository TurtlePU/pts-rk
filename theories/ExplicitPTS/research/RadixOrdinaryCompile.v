From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft CompactRecords CompactScope.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryHost RadixOrdinarySteps RadixOperandForest.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryLift RadixOrdinaryBudget RadixArgumentCompile RadixArgumentFlow RadixArgumentLayout RadixArgumentMachine.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition begin_file {U:Set} w b x es (o:term label U):=equation(shape(RadixArgumentMachine.Fetch RadixArgumentMachine.File)[owned w 0 x;shape RadixArgumentMachine.End[]])
 (shape RadixArgumentMachine.Resume[shape RadixArgumentMachine.Nil[];pile w b es;o]).
Definition file_out {U:Set} w b es(o:term label U):=equation(shape RadixArgumentMachine.Result[shape RadixArgumentMachine.Nil[];pile w b es])o.
Lemma base w b x lib es:logical x=library_node lib->T.width_ok b(@drawing unit x)->RadixArgumentLayout.legal_file lib->
 RadixArgumentCompile.bounded(RadixArgumentMachine.budget w b x+1)
 (RadixArgumentMachine.run RadixArgumentMachine.File w 0 x(RadixArgumentMachine.c RadixArgumentMachine.End[])(RadixArgumentMachine.c RadixArgumentMachine.Nil[])(RadixArgumentMachine.pile w b es(RadixArgumentMachine.c RadixArgumentMachine.Nil[]))(var tt))
 (equation(RadixArgumentMachine.c RadixArgumentMachine.Result[RadixArgumentMachine.c RadixArgumentMachine.Nil[];RadixArgumentMachine.pile w b(RadixArgumentLayout.roots lib 0 es)(RadixArgumentMachine.c RadixArgumentMachine.Nil[])])(var tt)).
Proof. intros Eq Wd Scope;eapply RadixArgumentCompile.append;[apply(@RadixArgumentCompile.file unit w b lib x Eq Wd(Scope)0 _ _ es _ (var tt))|apply RadixArgumentCompile.fixed,RadixBackendWire.one,RadixBackendWire.firing;reflexivity]. Qed.
Lemma pile_form {U:Set} w b es:rename native(@RadixArgumentMachine.pile U w b es(RadixArgumentMachine.c RadixArgumentMachine.Nil[]))=pile w b es.
Proof. unfold pile,RadixArgumentFlow.stack;rewrite rename_twice;reflexivity. Qed.
Lemma file {U:Set} w b x lib es(k:term label U):logical x=library_node lib->T.width_ok b(@drawing U x)->RadixArgumentLayout.legal_file lib->exists d,
 RadixBackendWire.path pos table(begin_file w b x es k)d d(file_out w b(RadixArgumentLayout.roots lib 0 es)k) /\ d<=RadixArgumentMachine.budget w b x+1.
Proof. intros Eq Wide Scope;destruct(@base w b x lib es Eq(@RadixArgumentFlow.var_width U unit b x Wide)Scope)as[d[F Cost]];
 pose proof(@RadixOrdinaryLift.active _ _ _ _ native(fun _:unit=>k)RadixArgumentMachine.pos pos RadixArgumentMachine.table table RadixArgumentHost.apol arg_active _ _ _ _ F)as Run;
 unfold graft,RadixArgumentMachine.run,RadixArgumentMachine.walk in Run;cbn [place sub_graph RadixArgumentMachine.c rename sub_term map]in Run;
 rewrite atree,own_ground,!pile_form,!stack_ground in Run;exists d;auto. Qed.
Definition scan_in {U:Set} w b es(o:term label U):=equation(pile w b es)(a(RadixArgumentHost.Scan RadixArgumentRead.Forest)[bytes(digits w 0);a(RadixArgumentHost.Core(RadixArgumentHost.H.Eval RadixOperandTokenMachine.EndEvents))[];
 a(RadixArgumentHost.Scan RadixArgumentRead.EndMap)[];o]).
Definition scan_out {U:Set} w b es(o:term label U):=equation(a(RadixArgumentHost.Scan RadixArgumentRead.Result)[tape(RadixArgumentRead.all_events b es []);dir w(rev(RadixArgumentLayout.directory es 0));bytes(digits w(RadixArgumentLayout.total es))])o.
Lemma scan {U:Set} w b es(o:term label U):RadixArgumentLayout.total es<=2^w->RadixBackendWire.path pos table(scan_in w b es o)(RadixArgumentRead.total_cost w es)(RadixArgumentRead.total_cost w es)(scan_out w b es o).
Proof. intro Fit;pose proof(@RadixArgumentFlow.surveyed unit w b es(var tt)Fit)as P;cbn zeta in P;
 pose proof(@RadixOrdinaryLift.active _ _ _ _ ars(fun _:unit=>o)RadixArgumentHost.pos pos RadixArgumentHost.table table (fun _=>eq_refl)h_active _ _ _ _ P)as Run;
 unfold graft in Run;cbn [place sub_graph rename sub_term map]in Run;rewrite !aword,!RadixOrdinarySteps.ground in Run;
 pose proof(@stack_ground unit U)as G;pose proof(@tape_ground unit U)as H;pose proof(@dir_ground unit U)as Y;unfold pile in G;unfold tape in H;unfold dir in Y;now rewrite G,H,Y in Run. Qed.
Definition evaluating {U:Set} w b es(o:term label U):=equation(tape(RadixArgumentRead.all_events b es []))(a(RadixArgumentHost.Core(RadixArgumentHost.H.Eval RadixOperandTokenMachine.Run))[bytes(digits w 0);a(RadixArgumentHost.Core(RadixArgumentHost.H.Eval RadixOperandTokenMachine.Nil))[];o]).
Lemma eval {U:Set} w b es(o:term label U):b<=w->Forall(RadixArgumentWidths.valid b)es->let d:=RadixOperandTokenMachine.cost w(RadixArgumentRead.all_events b es [])in
 RadixBackendWire.path pos table(evaluating w b es o)d d(equation(data w(RadixArgumentLayout.text es))o).
Proof. intros Gap Safe d;pose proof(@RadixArgumentFlow.evaluated unit w b es RadixJointInput.nil(var tt)Gap Safe)as P;cbn zeta in P;
 pose proof(@RadixOrdinaryLift.active _ _ _ _ ars(fun _:unit=>o)RadixArgumentHost.pos pos RadixArgumentHost.table table(fun _=>eq_refl)h_active _ _ _ _ P)as Run;
 unfold graft in Run;cbn [place sub_graph rename sub_term map]in Run;rewrite aword,RadixOrdinarySteps.ground in Run;
 pose proof(@tape_ground unit U)as G;pose proof(@data_ground unit U)as Y;unfold tape in G;unfold data in Y;now rewrite G,Y in Run. Qed.
