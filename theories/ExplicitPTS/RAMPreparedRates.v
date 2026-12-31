From Stdlib Require Import Arith.PeanoNat List Lia setoid_ring.ArithRing.
From PTSrk.ExplicitPTS Require Import RecordCodec PRAMScan PRAMState PRAMProgram RAMForestDriver RAMForestScope
 RAMForestProgram HeadColumns FrameDriver RankDriver RankCost RAMEraseDriver RAMEraseRates RAMCompactPreparation.

Definition front_factor:=FrameDriver.per_record+20*1000.
Definition rank_factor:=HeadColumns.head_budget+33*1000.
Definition coefficient c:=front_factor+rank_factor+(60*c+14*1000).

Lemma low_rates n:let h:=scan_depth n in let l:=h+5 in
 charge n+grade n<=front_factor*l^3 /\RankDriver.cost h<=rank_factor*l^3.
Proof.
 intros h l;assert (One:1<=l) by (unfold l;lia).
 assert (L:l<=l^3 /\l*l<=l^3) by (clear -One;cbn [Nat.pow];nia).
 split.
 - unfold charge,grade,price,front_factor;fold h.
   assert (H:h<=l) by (unfold l;lia).
   remember per_record as f;clear Heqf;clearbody l;clearbody h;
   destruct L as [L _];rewrite Nat.mul_add_distr_r.
   assert (FL:f*1<=f*l^3) by (apply Nat.mul_le_mono_l;lia);lia.
 - unfold RankDriver.cost,RankCost.rate,rank_factor.
   assert (Pow:scan_depth (2^h)=S h) by (unfold scan_depth;now rewrite Nat.log2_pow2 by lia).
   rewrite Pow;assert (B:(h+1)*(S h+1)<=l*l) by (apply Nat.mul_le_mono;unfold l;lia).
   remember head_budget as f;clear Heqf;clearbody l;clearbody h;destruct L as [L LL];rewrite Nat.mul_add_distr_r.
   assert (FL:f*1<=f*l^3) by (apply Nat.mul_le_mono_l;lia);nia.
Qed.

Theorem budget_rates n bits c:4+bits<=c*(scan_depth n+5)->let l:=scan_depth n+5 in
 time_bound n bits<=coefficient c*l^3 /\work_bound n bits<=9*(n+1)*coefficient c*l^4.
Proof.
 intros W l;destruct (low_rates n) as [F R];fold l in F,R;pose proof (arena_rate n (4+bits) c W) as A;fold l in A.
 assert (T:time_bound n bits<=coefficient c*l^3).
 { unfold time_bound,coefficient;rewrite Nat.mul_add_distr_r,(Nat.mul_add_distr_r front_factor rank_factor);
   apply Nat.add_le_mono;[apply Nat.add_le_mono|];assumption. }
 split;[exact T|].
 assert (Cap:2^scan_depth n<=2*(n+1)).
 { unfold scan_depth;rewrite Nat.pow_succ_r';destruct n as [|n];[cbn;lia|pose proof (Nat.log2_spec (S n) ltac:(lia));lia]. }
 set (k:=size_for n);set (width:=9*(n+1)*l).
 assert (Wide:k+1<=9*(n+1)) by (pose proof (padded_bound n);fold k in H;lia).
 assert (D:scan_depth k+1<=l) by (pose proof (PRAMTables.scan_depth_mono k (S k) ltac:(lia));pose proof (arena_depth n);
  change (scan_depth (S k)<=scan_depth n+4) in H0;unfold l;lia).
 assert (WideA:(scan_depth k+1)*(k+1)<=width) by (unfold width;rewrite Nat.mul_comm;apply Nat.mul_le_mono;assumption).
 assert (One:1<=l) by (unfold l;lia);assert (Width:2*(n+1)<=width) by (unfold width;clear -One;nia).
 assert (Total:work_bound n bits<=width*time_bound n bits).
 { unfold work_bound,time_bound;fold k;rewrite !Nat.mul_add_distr_l.
   assert (V:(n+1)*charge n+(n+1)*grade n<=width*charge n+width*grade n) by (apply Nat.add_le_mono;apply Nat.mul_le_mono_r;lia).
   apply Nat.add_le_mono;[apply Nat.add_le_mono;[exact V|apply Nat.mul_le_mono_r;lia]|apply Nat.mul_le_mono_r;rewrite <-Nat.mul_add_distr_l;exact WideA]. }
 eapply Nat.le_trans;[exact Total|];eapply Nat.le_trans;[apply Nat.mul_le_mono_l,T|].
 unfold width;clear;cbn [Nat.pow];apply Nat.eq_le_incl;ring.
Qed.
