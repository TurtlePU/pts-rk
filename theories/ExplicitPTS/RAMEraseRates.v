From Stdlib Require Import Arith.PeanoNat List Lia setoid_ring.ArithRing.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMTables PRAMNames PRAMInputBounds RAMErasePacking RAMEraseTables RAMEraseDriver MachineRun.
Lemma padded_bound n:size_for n<=8*(n+1).
Proof. pose proof (capacity_bound (sample n));unfold capacity,rounds,sample in H;rewrite repeat_length in H;unfold size_for;lia. Qed.
Lemma arena_depth n:let k:=size_for n in scan_depth (S k)<=scan_depth n+4.
Proof.
 intros k;set (h:=scan_depth n);set (cap:=2^h);assert (C:0<cap) by (apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia).
 assert (B:S k<=2^(3+h)) by (unfold k,size_for;rewrite Nat.pow_add_r;change (2^3) with 8;fold h cap;pose proof (covers n);fold h cap in H;lia).
 apply Nat.log2_le_mono in B;rewrite Nat.log2_pow2 in B by lia;unfold scan_depth at 1;lia.
Qed.
Lemma arena_rate n w c:w<=c*(scan_depth n+5)->let l:=scan_depth n+5 in cost n w<=(60*c+14*1000)*l^3.
Proof.
 intros W l;set (h:=scan_depth n);set (k:=size_for n);set (d:=scan_depth k);set (e:=scan_depth (S k)).
 assert (H:h+5=l) by reflexivity;assert (D:d+1<=l) by (pose proof (scan_depth_mono k (S k) ltac:(lia)) as J;pose proof (arena_depth n) as B;change (d<=e) in J;change (e<=h+4) in B;lia).
 assert (E:e<=l) by (pose proof (arena_depth n) as B;change (e<=h+4) in B;lia).
 assert (LP:0<l) by lia;assert (G:40+16*d<=56*l) by lia.
 assert (WW:w<=c*l) by exact W.
 assert (V:w*(40+16*d)<=c*l*(56*l)) by (apply Nat.mul_le_mono;assumption).
 assert (Y:2*e*(40+16*d)<=2*l*(56*l)) by (apply Nat.mul_le_mono;lia).
 assert (Z:d*(2*e*(40+16*d)+35*d+112)<=l*(2*l*(56*l)+35*l+112)) by (apply Nat.mul_le_mono;lia).
 assert (T:(h+2)*(S h+2)<=l*l) by (apply Nat.mul_le_mono;lia).
 assert (L3:l*l<=l^3) by (cbn [Nat.pow];nia).
 assert (V3:c*l*l<=c*l^3) by (rewrite <-Nat.mul_assoc;apply Nat.mul_le_mono_l;assumption).
 unfold cost,table_bound,group_depth,pair_bits;fold h k d e.
 assert (Pow:scan_depth (2^h)=S h) by (unfold scan_depth;now rewrite Nat.log2_pow2 by lia).
 rewrite Pow;change (scan_depth n) with h;clear -V Z D T L3 V3 LP;clearbody h d e l;cbn [Nat.pow] in L3,V3 |- *. nia.
Qed.
Theorem driver_rates n w top c:w<=c*(scan_depth n+5)->let l:=scan_depth n+5 in let cs:=driver n w top in
 time cs<=(60*c+14*1000)*l^3 /\ effort cs<=9*(n+1)*(60*c+14*1000)*l^4.
Proof.
 intros W l cs;destruct (cost_limit n w top) as [T E];fold cs in T,E;pose proof (arena_rate n w c W) as C;fold l in C.
 split;[eapply Nat.le_trans;[exact T|exact C]|];eapply Nat.le_trans;[exact E|];set (k:=size_for n).
 assert (Width:k+1<=9*(n+1)) by (pose proof (padded_bound n);fold k in H;lia).
 assert (D:scan_depth k+1<=l) by (pose proof (scan_depth_mono k (S k) ltac:(lia));pose proof (arena_depth n);change (scan_depth (S k)<=scan_depth n+4) in H0;unfold l;lia).
 eapply Nat.le_trans;[apply Nat.mul_le_mono;[apply Nat.mul_le_mono;[exact D|exact Width]|exact C]| ];clear;cbn [Nat.pow];match goal with |- ?a <= ?b =>replace a with b by ring;apply Nat.le_refl end.
Qed.
