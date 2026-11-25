(** The raw work recurrence is polynomial at each instruction node. Iterating
    it grows the exponent; it does not add a tower level per expanded node. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import CertificateWorkEnvelope CertificateSkeletonPacketCost
  CertificateSkeletonEndpointCost CertificateSkeletonWorkEnvelope.

Module CertificateSkeletonWorkPower.
Import CertificateSkeletonPacketCost.CertificateSkeletonPacketCost
  CertificateSkeletonEndpointCost.CertificateSkeletonEndpointCost
  CertificateSkeletonWorkEnvelope.CertificateSkeletonWorkEnvelope.

Lemma power_product Z i j a b : a<=Z^i -> b<=Z^j -> a*b<=Z^(i+j).
Proof. intros; rewrite Nat.pow_add_r; apply Nat.mul_le_mono; assumption. Qed.
Lemma power_iterate Z i j a : a<=Z^i -> a^j<=Z^(i*j).
Proof. intro H; rewrite Nat.pow_mul_r; apply Nat.pow_le_mono_l,H. Qed.
Lemma power_up Z i j : 1<=Z -> i<=j -> Z^i<=Z^j.
Proof. intros; apply Nat.pow_le_mono_r; lia. Qed.
Lemma power_contains Z k : 1<=Z -> 1<=k -> Z<=Z^k.
Proof.
  intros; replace Z with (Z^1) at 1 by apply Nat.pow_1_r.
  apply power_up; assumption.
Qed.

Lemma charge_power X Z : X+1<=Z -> subst_charge X<=Z^4.
Proof.
  intro H; eapply Nat.le_trans with (m:=(X+1)^4).
  - unfold subst_charge; cbn [Nat.pow]; nia.
  - apply Nat.pow_le_mono_l,H.
Qed.

Lemma packet_power X Z : X+128<=Z -> packet_work (8*(X+1))<=Z^27.
Proof.
  intro H; assert (HZ : 128<=Z) by lia.
  assert (HW : CertificateWorkEnvelope.worker_base (2*(8*(X+1))+2)<=Z^3).
  { unfold CertificateWorkEnvelope.worker_base; cbn [Nat.pow]; nia. }
  assert (HC : 128*64<=Z^2) by (cbn [Nat.pow];nia).
  assert (WW : CertificateWorkEnvelope.worker_work (2*(8*(X+1))+2)<=Z^26).
  { unfold CertificateWorkEnvelope.worker_work.
    replace 26 with (2+3*8) by lia; apply power_product; [exact HC|apply power_iterate,HW]. }
  assert (PM : packet_mass (8*(X+1))<=Z^12).
  { unfold packet_mass; replace 12 with (3*4) by lia; apply power_iterate; cbn [Nat.pow];nia. }
  assert (SM : 3+2*(8*(X+1))<=Z^2) by (cbn [Nat.pow];nia).
  pose proof (power_up Z 2 26 ltac:(lia) ltac:(lia)) as P2.
  pose proof (power_up Z 12 26 ltac:(lia) ltac:(lia)) as P12.
  unfold packet_work; replace 27 with (26+1) by lia; rewrite Nat.pow_add_r,Nat.pow_1_r; nia.
Qed.

Theorem advance_power X Z : X+128<=Z -> advance X+128<=Z^28.
Proof.
  intro H; assert (HZ : 128<=Z) by lia.
  assert (SM : 128*(X+1)^4<=Z^5).
  { replace 5 with (1+4) by lia; apply power_product; [rewrite Nat.pow_1_r;lia|apply Nat.pow_le_mono_l;lia]. }
  pose proof (charge_power X Z ltac:(lia)) as CH.
  pose proof (power_contains Z 4 ltac:(lia) ltac:(lia)) as P4.
  assert (PA : 4+subst_charge X<=Z^5).
  { replace 5 with (4+1) by lia; rewrite Nat.pow_add_r,Nat.pow_1_r; nia. }
  assert (EW : 8*(4+subst_charge X)*(X+1)<=Z^7).
  { replace 7 with (6+1) by lia; apply power_product; [|rewrite Nat.pow_1_r;lia].
    replace 6 with (1+5) by lia; apply power_product; [rewrite Nat.pow_1_r;lia|exact PA]. }
  pose proof (packet_power X Z H) as PW.
  pose proof (power_up Z 5 27 ltac:(lia) ltac:(lia)) as P5.
  pose proof (power_up Z 7 27 ltac:(lia) ltac:(lia)) as P7.
  pose proof (power_contains Z 27 ltac:(lia) ltac:(lia)) as P27.
  unfold advance; replace 28 with (27+1) by lia; rewrite Nat.pow_add_r,Nat.pow_1_r; nia.
Qed.

Theorem envelope_power k C : envelope k C+128<=(C+128)^(28^k).
Proof.
  induction k as [|k IH].
  - cbn [envelope Nat.pow]; lia.
  - cbn [envelope]; eapply Nat.le_trans; [apply advance_power with (Z:=envelope k C+128);lia|].
    eapply Nat.le_trans; [apply Nat.pow_le_mono_l; exact IH|].
    rewrite <-Nat.pow_mul_r,Nat.pow_succ_r'; rewrite Nat.mul_comm; reflexivity.
Qed.

End CertificateSkeletonWorkPower.
Print Assumptions CertificateSkeletonWorkPower.advance_power.
Print Assumptions CertificateSkeletonWorkPower.envelope_power.
