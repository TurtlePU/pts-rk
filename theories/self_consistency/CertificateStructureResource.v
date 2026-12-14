(** Parallel transport's field coefficient separates the current source
    term bound K from expanded certificate structure M. Equality-code mass
    is not a coefficient of this recurrence. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import CertificateParallelResource.

Module CertificateStructureResource.
Import CertificateParallelResource.CertificateParallelResource.

Definition field_bound M K := (2^K+M+64)^4.
Definition coefficient M K := (field_bound M K+64)^4.
Lemma field_bounds M K :
  1 <= field_bound M K /\ M <= field_bound M K /\ M^2 <= field_bound M K /\
  2^K <= field_bound M K /\ M^2*2^K <= field_bound M K.
Proof.
  unfold field_bound; set (Z := 2^K+M+64).
  assert (HM : M <= Z) by (unfold Z; lia).
  assert (HE : 2^K <= Z) by (unfold Z; lia).
  assert (HZ : 64 <= Z) by (unfold Z; lia).
  assert (HMM : M^2 <= Z^2) by (apply Nat.pow_le_mono_l,HM).
  assert (HME : M^2*2^K <= Z^2*Z) by (apply Nat.mul_le_mono; assumption).
  cbn [Nat.pow] in HMM,HME |- *; nia.
Qed.

Lemma coefficient_bound M K :
  64*(field_bound M K+1) <= coefficient M K.
Proof. unfold coefficient; set (x := field_bound M K); cbn [Nat.pow]; nia. Qed.

Lemma field_pair_bound M K : 1+2^K+M^2 <= field_bound M K.
Proof.
  unfold field_bound; set (Z := 2^K+M+64).
  assert (HM : M <= Z) by (unfold Z; lia).
  assert (HE : 2^K <= Z) by (unfold Z; lia).
  assert (HZ : 64 <= Z) by (unfold Z; lia).
  assert (HMM : M^2 <= Z^2) by (apply Nat.pow_le_mono_l,HM).
  cbn [Nat.pow] in HMM |- *; nia.
Qed.

Lemma envelope_power k C : 1 <= C ->
  mass_envelope k C+1 <= (C+2)^(5^k).
Proof.
  intro HC; induction k as [|k IH].
  - cbn [mass_envelope Nat.pow]; nia.
  - assert (HX : 2<=mass_envelope k C+1).
    { pose proof (envelope_inflation k C); lia. }
    cbn [mass_envelope].
    eapply Nat.le_trans with (m:=(mass_envelope k C+1)^5).
    + set (x:=mass_envelope k C+1) in *; cbn [Nat.pow]; nia.
    + eapply Nat.le_trans; [apply Nat.pow_le_mono_l; exact IH|].
      rewrite <-Nat.pow_mul_r; apply Nat.pow_le_mono_r; cbn [Nat.pow]; nia.
Qed.

Lemma power_positive b k : 1<=b -> 1<=b^k.
Proof. intro H; induction k; cbn [Nat.pow]; nia. Qed.
Lemma power_input b k : 1<=b -> 1<=k -> b<=b^k.
Proof.
  intros HB HK; replace b with (b^1) at 1 by apply Nat.pow_1_r.
  apply Nat.pow_le_mono_r; lia.
Qed.
Lemma power_padding b k x : 2<=b -> 1<=k -> x<=b^k -> x+b<=b^(k+2).
Proof.
  intros HB HK HX; pose proof (power_input b k ltac:(lia) HK) as HP.
  rewrite Nat.pow_add_r.
  eapply Nat.le_trans with (m:=b^k*2); [lia|].
  apply Nat.mul_le_mono_l; cbn [Nat.pow]; nia.
Qed.

Lemma coefficient_power M K : 2^K+64<=M -> coefficient (3*M) K+2<=M^40.
Proof.
  intro HM; assert (H64 : 64<=M) by lia.
  assert (Hbase : 2^K+3*M+64<=M^2) by (cbn [Nat.pow]; nia).
  assert (HF : field_bound (3*M) K<=M^8).
  { unfold field_bound; eapply Nat.le_trans; [apply Nat.pow_le_mono_l; exact Hbase|].
    rewrite <-Nat.pow_mul_r; reflexivity. }
  (* Keep room for the envelope's additive seed. *)
  assert (HF9 : field_bound (3*M) K+64<=M^9).
  { pose proof (power_input M 8 ltac:(lia) ltac:(lia)) as HP.
    replace 9 with (8+1) by lia; rewrite Nat.pow_add_r,Nat.pow_1_r; nia. }
  assert (HC36 : coefficient (3*M) K<=M^36).
  { unfold coefficient; eapply Nat.le_trans; [apply Nat.pow_le_mono_l; exact HF9|].
    rewrite <-Nat.pow_mul_r; reflexivity. }
  eapply Nat.le_trans with (m:=M^38).
  - eapply Nat.le_trans; [|exact (power_padding M 36 _ ltac:(lia) ltac:(lia) HC36)]; lia.
  - apply Nat.pow_le_mono_r; lia.
Qed.

Definition exponent K := 41*5^(2*K).
Lemma advance_bound M K : 2^K+64<=M ->
  mass_envelope (2*K) (coefficient (3*M) K)+M <= M^(exponent K).
Proof.
  intro HM; pose proof (coefficient_power M K HM) as HC.
  pose proof (coefficient_bound (3*M) K) as Hpos.
  pose proof (envelope_power (2*K) (coefficient (3*M) K) ltac:(lia)) as HE.
  assert (HP : 1<=5^(2*K)) by (apply power_positive; lia).
  assert (HB : mass_envelope (2*K) (coefficient (3*M) K) <= M^(40*5^(2*K))).
  { eapply Nat.le_trans with (m:=(coefficient (3*M) K+2)^(5^(2*K))); [lia|].
    eapply Nat.le_trans; [apply Nat.pow_le_mono_l; exact HC|].
    rewrite <-Nat.pow_mul_r; reflexivity. }
  pose proof (power_input M (40*5^(2*K)) ltac:(lia) ltac:(nia)) as HX.
  eapply Nat.le_trans with (m:=M^(40*5^(2*K)+1)).
  - rewrite Nat.pow_add_r,Nat.pow_1_r; nia.
  - apply Nat.pow_le_mono_r; unfold exponent; nia.
Qed.

End CertificateStructureResource.
Print Assumptions CertificateStructureResource.field_bounds.
Print Assumptions CertificateStructureResource.coefficient_bound.
Print Assumptions CertificateStructureResource.envelope_power.
Print Assumptions CertificateStructureResource.advance_bound.
