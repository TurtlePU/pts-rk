From Stdlib Require Import Arith.PeanoNat List Bool Lia setoid_ring.ArithRing.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState PRAMNames PRAMTables PRAMInputBounds
 RAMErasePacking RAMEraseArena RAMEraseDriver RAMEraseTables RAMEraseRates RAMEraseNetTable RAMEraseNetRows
 MachineRun NetBounds NetPrecision NetStore NetScheduleBound NetFrameWidth NetWidthAnalysis NetAdditive NetKernelBudget RAMScaledWidth RAMStaticCode.

Definition envelope n w top:=let k:=size_for n in 64+w+top+4*(k+1)*(scan_depth (S k)+4).
Lemma double_cap n:2^scan_depth n<=2*(n+1).
Proof. pose proof (capacity_bound (sample n));unfold capacity,rounds,sample in H;now rewrite repeat_length in H. Qed.

Theorem certified n w top:pass 308 (envelope n w top) (RAMEraseDriver.driver n w top).
Proof.
 set (K:=envelope n w top);set (k:=size_for n);set (d:=scan_depth (S k)).
 assert (Shape:K=64+w+top+4*(k+1)*(d+4)) by reflexivity.
 assert (Nk:n<=k) by (unfold k,size_for;lia).
 assert (D:scan_depth n<=d) by (apply scan_depth_mono;lia).
 assert (Dk:scan_depth k<=d) by (apply scan_depth_mono;lia).
 assert (C:2^scan_depth k<=2*(k+1)) by apply double_cap.
 set (xs:=sample n);assert (N:length xs=n) by (unfold xs,sample;apply repeat_length).
 assert (R:rounds xs=scan_depth n) by (unfold rounds;now rewrite N).
 assert (Cap:capacity xs<=k) by (unfold capacity;rewrite R;unfold k,size_for;lia).
 assert (Stride:stride xs=k) by (rewrite stride_size,N;reflexivity).
 assert (Pow:2^scan_depth (capacity xs)<=2*(k+1)) by (eapply Nat.le_trans;[apply double_cap|lia]).
 assert (Factors:4*(k+1)*(d+4)>=4*(k+1) /\ 4*(k+1)*(d+4)>=4*d) by nia.
 unfold RAMEraseDriver.driver;fold xs k;apply pass_app.
 - eapply Forall_impl;[|apply (assembled xs K);rewrite ?Stride,?R;lia].
   intros c [[L Dest] [Width OK]];split;[split;[intro t;specialize (L t);lia|lia]|split;assumption].
 - apply table_pass;unfold pair_bits;fold d;try lia.
   assert ((S(scan_depth k))*k<= (d+4)*(4*(k+1))) by (apply Nat.mul_le_mono;lia).
   rewrite Nat.mul_comm in H;lia.
Qed.
Theorem properties n w top h A B b:let K:=envelope n w top in h<=A->1<=A->A<=B->K<2^A->all_small B b->
 let cs:=RAMEraseDriver.driver n w top in
 bounded_run h b cs (B+A*RAMEraseDriver.cost n w) /\
 source_size cs<=266*RAMEraseDriver.cost n w /\Forall (fits 308 K) cs.
Proof.
 intros K H One HB Word Fit cs;pose proof (certified n w top) as P;fold K cs in P.
 destruct (cost_limit n w top) as [T _];fold cs in T.
 destruct (linear_run h cs b A B (pass_linear _ _ _ P) H One HB Fit (pass_literals _ _ _ _ P Word)) as [Peak End].
 split;[apply budget_grows with (U:=B+A*time cs);[apply Nat.add_le_mono_l,Nat.mul_le_mono_l,T|now split]|].
 split;[eapply Nat.le_trans;[apply (pass_source _ _ _ P)|apply Nat.mul_le_mono_l,T]|exact (pass_fits _ _ _ P)].
Qed.
Lemma envelope_rate n w:envelope n w (S n)<=64+w+S n+36*(n+1)*(scan_depth n+8).
Proof.
 set (k:=size_for n);pose proof (arena_depth n) as D;fold k in D;pose proof (padded_bound n) as W;fold k in W.
 change (scan_depth (S k)<=scan_depth n+4) in D;unfold envelope;fold k;apply Nat.add_le_mono_l,Nat.mul_le_mono;lia.
Qed.
Lemma precision_bits n w:envelope n w (S n)<2^(11+scan_depth n+scan_depth n+w).
Proof.
 pose proof (envelope_rate n w) as E;set (h:=scan_depth n);fold h in E;set (u:=2^h).
 assert (U:1<=u) by (unfold u;apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia).
 assert (N:n<=u) by apply PRAMScan.covers.
 assert (Bin:forall j,j+1<=2^j) by (intro j;induction j;[cbn;lia|rewrite Nat.pow_succ_r';lia]).
 pose proof (Bin h) as H;fold u in H;pose proof (Bin w) as W.
 assert (Product:(n+1)*(h+8)<=2*u*(9*u)) by (apply Nat.mul_le_mono;lia).
 rewrite !Nat.pow_add_r;change (2^11) with 2048;fold u;set (v:=2^w) in *.
 assert (Mass:2048*u*u+v<=2048*u*u*v+1) by (clear -U W;nia).
 clearbody u v h;nia.
Qed.
