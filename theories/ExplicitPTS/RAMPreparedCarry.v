From Stdlib Require Import Arith.PeanoNat List Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec FrameDriver RAMParallelFrame RAMForestProgram RAMForestDriver
 RAMForestDirectory RAMForestScope FileRankDriver RankDriver RAMEraseArena RAMEraseDriver RAMEraseInputs RAMCompactPreparation
 PRAMScan PRAMProgram PRAMState RadixMachine MachineRun.
Import ListNotations.

Lemma frame_low w k m p:5<p->forall i,run (FrameDriver.driver w k) m p i=m p i.
Proof.
 intros P i;unfold FrameDriver.driver,FrameDriver.columns;rewrite run_app;cbn [run];rewrite run_app;cbn [run].
 rewrite untouched by (change (p<>5);lia);rewrite other_scans by lia.
 repeat (rewrite untouched by (cbn [frame decode_end decode_tag decode_arg BankLayout.column destination];lia)).
 reflexivity.
Qed.
Lemma front_low (ws:list nat) m k p:5<p<40->forall i,run (preprocess (length ws) k) m p i=m p i.
Proof.
 intros P i;set (xs:=records ws);set (n:=length xs);assert (N:length ws/4=n) by (unfold n,xs,records;now rewrite length_map,length_seq).
 unfold preprocess;rewrite N,!run_app;set (u:=run (FrameDriver.driver (length ws) k) m);set (s:=run (forest n) u).
 destruct (sanitized n public (run (directory_program n) s)) as [_ [Clean _]];rewrite Clean.
 destruct (existsb (Nat.eqb p) public) eqn:B;[apply public_mem in B;lia|].
 rewrite dir_keeps by lia;unfold s,n;rewrite (forest_keeps xs u p);[apply frame_low;lia|].
 intros t T;assert (I:In t (seq 3 9)) by (apply in_seq;lia);cbn in I;
 repeat (destruct I as [I|I];[subst t;shelve|]);contradiction.
 Unshelve. all: cbn [writes];unfold tower,temp;lia.
Qed.
Theorem tree_ports ws bits m:(forall i,m 0 i=array ws i)->forall p,5<p<40->forall i,
 run (RAMCompactPreparation.program (length ws) bits) m p i=m p i.
Proof.
 intros Raw p P i;set (xs:=records ws);set (n:=length xs);assert (N:length ws/4=n) by (unfold n,xs,records;now rewrite length_map,length_seq).
 set (fr:=preprocess (length ws) Framing.library);set (u:=run fr m);set (sc:=RAMForestScope.scope n);set (s:=run sc u).
 set (rk:=RankDriver.program n (scan_depth n));set (v:=run rk s).
 destruct (preprocessing_from_words ws m Framing.library Raw) as [_ [F [Dir _]]];fold xs n fr u in F,Dir.
 destruct (after_scope_inputs xs u F Dir) as [[[[Tag [End Arg]] H] O] _];fold n sc s in H,O,Tag,End,Arg.
 destruct (scope_execute xs u F Dir) as [_ [_ [_ [_ SK]]]];fold n sc s in SK.
 assert (RK:forall q,q<100->forall j,v q j=s q j) by apply rank_keeps.
 assert (AI:RAMEraseArena.inputs xs v).
 { split;[split;[repeat split;intros j;rewrite RK by lia;auto|intros j J;rewrite RK by lia;apply H,J]|intros j J;rewrite RK by lia;apply O,J]. }
 destruct (raw_arenas xs v (4+bits) (S n) AI) as [_ [_ [_ Keep]]];fold n in Keep.
 unfold RAMCompactPreparation.program;rewrite N,!run_app;fold fr u sc s rk v;rewrite Keep,RK,SK by lia;apply front_low,P.
Qed.
