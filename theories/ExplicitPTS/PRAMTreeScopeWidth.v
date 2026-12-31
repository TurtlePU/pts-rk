From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWidthAnalysis NetAdditive NetFleetWidth NetFleetPeak NetControllerLiterals NetKernelBudget NetScheduleBound NetFormWidth NetGain NetStore
 PRAMProgram PRAMState PRAMScan PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix FrameDriver TreeScopeDriver.
Import ListNotations.

Definition filter n:=[atrow n 34 TreeScopeDriver.check].
Definition limit n A B:=product (filter 0)*(B+8*TreeScopeDriver.per_lane*A)+64*(scan_depth n+2).
Lemma locals n:command_list 320 (filter n)=TreeScopeDriver.prep n.
Proof. change (PRAMColumns.code 320 (Put n 34 TreeScopeDriver.check)++[]=TreeScopeDriver.prep n);now rewrite app_nil_r. Qed.
Lemma local_safe n:Forall (safe_kernel 320) (filter n).
Proof. repeat constructor. Qed.
Lemma local_literals n:bounded_literals n (filter n).
Proof. unfold bounded_literals,filter;fixed_literals. Qed.
Lemma cost_filter n:duration (filter n)=TreeScopeDriver.per_lane.
Proof. change (TreeScopeDriver.per_lane+0=TreeScopeDriver.per_lane);lia. Qed.
Theorem scope_shape n:let cs:=TreeScopeDriver.program n in
 Forall (NetKernelBudget.fits (321+TreeScopeDriver.per_lane) (S n)) cs /\source_size cs<=8*TreeScopeDriver.per_lane+64*(scan_depth n+2).
Proof.
 intros cs;unfold cs,TreeScopeDriver.program;rewrite <-locals;
 assert (Mass:Forall (fun k=>fan k<=S n) (filter n)) by (constructor;[change (n<=S n);lia|constructor]);
 split.
 - apply Forall_app;split;[rewrite <-(cost_filter n);apply (sequence_ports 320 _ (S n) (local_safe n) Mass)|apply reduction_ports;lia].
 - rewrite source_app;apply Nat.add_le_mono;[rewrite <-(cost_filter n);apply all_sources|apply reduction_source].
Qed.
Theorem scope_precision n h b A B:h<=A->1<=A->immediate_limit n<2^A->A<=B->all_small B b->
 bounded_run h b (TreeScopeDriver.program n) (limit n A B).
Proof.
 intros H One Lit AB All;assert (L:small_constants A (filter n)).
 { eapply Forall_impl;[|apply local_literals];intros k K;exact (Nat.le_lt_trans _ _ _ K Lit). }
 pose proof (fleet_width h 320 (filter n) A H One (local_safe n) L b B AB All) as Raw;
 rewrite locals,cost_filter in Raw;change (product (filter n)) with (product (filter 0)) in Raw.
 set (V:=product (filter 0)*(B+8*TreeScopeDriver.per_lane*A));fold V in Raw;
 assert (BV:B<=V) by (unfold V;pose proof (product_pos (filter 0));nia).
 set (u:=flow h b (TreeScopeDriver.prep n));pose proof (check_reduction n n 34 32 33 h u V ltac:(lia) (Nat.le_refl _) (widens A V _ ltac:(lia) Lit) (proj2 Raw)) as End.
 unfold TreeScopeDriver.program,limit;fold V;apply budget_app with (U:=V);[exact Raw|exact End|lia].
Qed.
