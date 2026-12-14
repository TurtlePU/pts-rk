From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetFrameWidth NetWidthAnalysis NetAdditive NetFleetWidth NetFleetPeak NetControllerLiterals NetKernelBudget NetScheduleBound NetFormWidth NetGain NetStore
 PRAMProgram PRAMState PRAMScan PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix FrameDriver
 TreeKeys TreeMove TreeDriver TreeLandmarks TreeScopeDriver.
Import ListNotations.

Definition moving n:=TreeMove.commands n++[save_body;save_domains n].
Definition moving_size n:=8*TreeDriver.rate n+40.
Definition moving_width n A B:=product (word_stages 1)*(B+8*TreeDriver.rate n*A)+40.
Lemma template_product n:product (word_stages n)=product (word_stages 1).
Proof. destruct n;reflexivity. Qed.
Lemma template_literals n:bounded_literals n (word_stages n).
Proof.
 destruct n as [|n];unfold bounded_literals,word_stages,row_program,TreeKeys.header,moves;rewrite !Forall_app;repeat split;fixed_literals.
Qed.
Lemma saves_additive n:Forall (fun c=>additive (lane_program c)) [save_body;save_domains n].
Proof. repeat constructor. Qed.
Lemma saves_source n:source_size [save_body;save_domains n]<=40.
Proof. vm_compute;lia. Qed.
Lemma saves_fits n:Forall (NetKernelBudget.fits 64 (4*(n+1))) [save_body;save_domains n].
Proof.
 constructor;[|constructor;[|constructor]].
 - split;[split;[intros [];change (2<64);lia|change (36<64);lia]|change (1<=4*(n+1));lia].
 - split;[split;[intros [];change (11<64);lia|change (37<64);lia]|change (n<=4*(n+1));lia].
Qed.
Theorem moving_shape n:let cs:=moving n in
 Forall (NetKernelBudget.fits (65+TreeDriver.rate n) (4*(n+1))) cs /\source_size cs<=moving_size n.
Proof.
 intros cs;pose proof (sequence_ports 64 (word_stages n) _ (valid_stages n) (bounded_fan n)) as K;
 pose proof (word_time n) as D;unfold cs,moving;split.
 - apply Forall_app;split;[eapply larger_ops;[|exact K]|eapply larger_ops;[|apply saves_fits]];lia.
 - rewrite source_app;pose proof (all_sources 64 (word_stages n)) as A;fold (TreeMove.commands n) in A;
   unfold moving_size;pose proof (saves_source n);lia.
Qed.
Theorem moving_precision n h b A B:h<=A->1<=A->immediate_limit n<2^A->A<=B->all_small B b->
 bounded_run h b (moving n) (moving_width n A B).
Proof.
 intros H One Lit AB All;assert (L:small_constants A (word_stages n)).
 { eapply Forall_impl;[|apply template_literals];intros k K;exact (Nat.le_lt_trans _ _ _ K Lit). }
 pose proof (fleet_width h 64 (word_stages n) A H One (valid_stages n) L b B AB All) as Raw;
 set (V:=product (word_stages 1)*(B+8*TreeDriver.rate n*A));set (cs:=TreeMove.commands n);
 assert (U:bounded_run h b cs V).
 { eapply budget_grows;[|exact Raw];unfold V;rewrite template_product;apply Nat.mul_le_mono_l,Nat.add_le_mono_l,Nat.mul_le_mono_r,Nat.mul_le_mono_l,word_time. }
 assert (BV:B<=V) by (unfold V;pose proof (product_pos (word_stages 1));nia).
 set (sv:=[save_body;save_domains n]);set (b':=flow h b cs).
 assert (SL:literal_bound sv V).
 { unfold sv,literal_bound;assert (J:1<2^V) by (eapply (widens 1 V 1);[lia|auto]).
   repeat (apply Forall_cons;[first [exact J|change (0<2^V);lia]|]);constructor. }
 pose proof (additive_list h sv (saves_additive n) V b' ltac:(lia) (proj2 U) SL) as Z;
 pose proof (saves_source n) as S;fold sv in S;unfold moving;fold cs sv;unfold moving_width;fold V;
 apply budget_app with (U:=V);[exact U|eapply budget_grows;[|exact Z];lia|lia].
Qed.
