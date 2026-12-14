From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.ExplicitPTS Require Import NetBits Serial.
From PTSrk.ExplicitPTS.research Require RadixVerdictFeed RadixMasterSpace.
Set Implicit Arguments.
(** A word of width w carries the same w serial bits whichever queue consumes
    it. Empty streams also have a constant-sized controller. *)
Definition field_rate b:=(24*1000)*(b+6).
Lemma fields b q:let w:=NetBits.width(S b)q in
 (q+1)*(w+5)<=field_rate b*(Serial.bits(S b)q+2).
Proof. intro w;pose proof(@RadixVerdictFeed.work_per_stream b q)as C;fold w in C;rewrite <-Nat.mul_assoc in C.
 eapply Nat.le_trans with(m:=field_rate b*(Serial.bits(S b)q+1));[|apply Nat.mul_le_mono_l;lia].
 eapply Nat.le_trans;[|exact C]. set(x:=(q+1)*(w+5));change(x<=2000*x);
 replace x with(1*x)at 1 by apply Nat.mul_1_l;apply Nat.mul_le_mono_r;lia. Qed.
Definition archive_rate b:=b+9+(24+S b)*(13*2800+5000*(S b)+4000).
Lemma archive b n:RadixMasterSpace.raw_cap b n<=archive_rate b*(n+2).
Proof. unfold RadixMasterSpace.raw_cap,archive_rate;set(k:=13*2800+5000*(S b)+4000);
 rewrite (Nat.mul_add_distr_r (b+9) ((24+S b)*k) (n+2)),(Nat.mul_assoc (24+S b) k (n+2));apply Nat.add_le_mono_r;nia. Qed.
Lemma linear d k f n:d<=k*f->f<=n->d<=k*n.
Proof. intros D F;eapply Nat.le_trans;[exact D|apply Nat.mul_le_mono_l,F]. Qed.
Lemma prefix_suffix prefix middle suffix n d v a z r w:
 1<=Nat.log2_up(n+2)->
 d<=prefix*(n+2)->v<=prefix*(n+2)*Nat.log2_up(n+2)->a<=middle*(n+2)->z<=a->
 r<=suffix*(n+1)->w<=suffix*(n+1)*Nat.log2_up(n+2)->
 d+(a+r)<=(prefix+middle+suffix)*(n+2) /\ v+(z+w)<=(prefix+middle+suffix)*(n+2)*Nat.log2_up(n+2).
Proof. intros L D V A Z R W;set(t:=Nat.log2_up(n+2))in *.
 assert(Aw:a<=middle*(n+2)*t)by(eapply Nat.le_trans;[exact A|replace(middle*(n+2))with(middle*(n+2)*1)at 1 by lia;apply Nat.mul_le_mono_l,L]).
 assert(R2:suffix*(n+1)<=suffix*(n+2))by(apply Nat.mul_le_mono_l;lia).
 pose proof(Nat.mul_le_mono_r _ _ t R2);rewrite !Nat.mul_add_distr_r;lia. Qed.
