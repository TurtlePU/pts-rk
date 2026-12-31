From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing PRAMScan PRAMProgram PRAMState PRAMExpressions
 MachineRun FrameDriver TreeMove TreeDriver TreeLandmarks NetFrontShape NetFiniteRun NetFrameWidth NetStore NetKernelBudget NetScheduleBound NetAdditive NetFleetWidth
 NetFormWidth NetControllerLiterals PRAMTreePrecision.
Import ListNotations.

Definition frame_time n:=FrameDriver.per_record+16*scan_depth n.
Definition ports n k:=66+forest_ports k+TreeDriver.rate n.
Definition lanes n k:=forest_lanes k+4*(n+1).
Definition load_size n k:=(forest_nodes k+10)*frame_time n+moving_size n.
Definition peak n A B:=moving_width n A (B+A*frame_time n).
Lemma stages w:mark w=FrameDriver.driver w Framing.claim++moving (w/4).
Proof. unfold mark,TreeDriver.from_words,moving;apply app_assoc_reverse. Qed.
Lemma mark_shape words k:let n:=words/4 in scan_depth n<=k->let cs:=mark words in
 Forall (NetKernelBudget.fits (ports n k) (lanes n k)) cs /\source_size cs<=load_size n k.
Proof.
 intros n K cs;set (fr:=FrameDriver.driver words Framing.claim);set (mv:=moving n);
 pose proof (framed_shape words Framing.claim k K) as Rows;fold fr in Rows;
 destruct (shape_cost _ _ _ _ fr Rows) as [_ [_ S]];
 destruct (driver_charge words Framing.claim) as [_ T];change (time fr<=frame_time n) in T;
 destruct (moving_shape n) as [F G];fold mv in F,G;
 assert (C:cs=fr++mv) by apply stages;rewrite C;split.
 - apply Forall_app;split.
   + eapply Forall_impl;[|exact Rows];intros x [W [L [R [D Rest]]]];split;[split;[intros [];cbn [NetStore.src];unfold ports;lia|unfold ports;lia]|unfold lanes;lia].
   + eapply Forall_impl;[|exact F];intros x;apply widen_fits;unfold ports,lanes;lia.
 - rewrite source_app;unfold load_size;apply Nat.add_le_mono;[eapply Nat.le_trans;[exact S|apply Nat.mul_le_mono_l,T]|exact G].
Qed.
Theorem mark_precision words k h b A B:let n:=words/4 in scan_depth n<=k->h<=A->1<=A->forest_words k<2^A->
 A<=B->all_small B b->bounded_run h b (mark words) (peak n A B).
Proof.
 intros n K H One L AB Small;set (fr:=FrameDriver.driver words Framing.claim);set (mv:=moving n);
 pose proof (framed_shape words Framing.claim k K) as F;fold fr in F;
 pose proof (shape_width h _ _ _ _ fr A B b F H One AB Small L) as Init;
 destruct (driver_charge words Framing.claim) as [_ T];change (time fr<=frame_time n) in T;
 set (V:=B+A*frame_time n);assert (I:bounded_run h b fr V) by (eapply budget_grows;[|exact Init];unfold V;apply Nat.add_le_mono_l,Nat.mul_le_mono_l,T).
 assert (Limit:immediate_limit n<=forest_words k).
 { pose proof (covers n);assert (2^scan_depth n<=2^k) by (apply Nat.pow_le_mono_r;lia);unfold immediate_limit,forest_words;lia. }
 set (r:=flow h b fr);assert (AV:A<=V) by (unfold V;lia);
 pose proof (moving_precision n h r A V H One (Nat.le_lt_trans _ _ _ Limit L) AV (proj2 I)) as M;fold mv in M;
 unfold peak;fold V;rewrite stages;fold fr mv;apply budget_app with (U:=V);[exact I|exact M|].
 unfold moving_width;pose proof (product_pos (word_stages 1));nia.
Qed.
