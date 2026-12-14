From Stdlib Require Import PeanoNat Lia.

(** The numerical test in Section 5 concerns functions on ordinary numbers.
    It makes no assumption that the example has a rank-preserving realizer. *)
Definition width n := Nat.log2_up (Nat.max 2 n).
Definition h n := 2 ^ (width n * width n).

Lemma width_positive n : 0 < width n.
Proof. unfold width. apply Nat.log2_up_pos. lia. Qed.

Lemma monotone_h x y : x <= y -> h x <= h y.
Proof.
  intro le. assert (w : width x <= width y).
  { unfold width. apply Nat.log2_up_le_mono. lia. }
  unfold h. apply Nat.pow_le_mono_r; [lia | nia].
Qed.

Theorem above_powers d n : 2 ^ d < n -> n ^ d < h n.
Proof.
  intro large. unfold h.
  assert (wide : d < width n).
  { unfold width. apply (proj1 (Nat.log2_up_lt_pow2 (Nat.max 2 n) d ltac:(lia))). lia. }
  assert (size : n <= 2 ^ width n).
  { pose proof (Nat.log2_up_spec (Nat.max 2 n) ltac:(lia)). unfold width. lia. }
  eapply Nat.le_lt_trans; [exact (Nat.pow_le_mono_l _ _ d size) |].
  rewrite <- Nat.pow_mul_r. apply Nat.pow_lt_mono_r; [lia | nia].
Qed.

Lemma width_exponential m : 0 < m -> width (2 ^ m) = m.
Proof.
  intro pos. unfold width.
  assert (enough : 2 ^ 1 <= 2 ^ m) by (apply Nat.pow_le_mono_r; lia).
  rewrite Nat.max_r by (cbn in enough; exact enough).
  apply Nat.log2_up_pow2. lia.
Qed.

Theorem iterates k n : Nat.iter (S k) h n = 2 ^ (width n ^ (2 ^ S k)).
Proof.
  induction k as [|k ih].
  - change (2 ^ (width n * width n) = 2 ^ (width n ^ 2)).
    rewrite Nat.pow_2_r. reflexivity.
  - change (h (Nat.iter (S k) h n) = 2 ^ (width n ^ (2 ^ S (S k)))). rewrite ih.
    unfold h at 1. rewrite width_exponential by
      (apply Nat.neq_0_lt_0, Nat.pow_nonzero; pose proof (width_positive n); lia).
    rewrite (Nat.pow_succ_r' 2 (S k)), (Nat.mul_comm 2 (2 ^ S k)),
      (Nat.pow_mul_r (width n) (2 ^ S k) 2), Nat.pow_2_r. reflexivity.
Qed.

Theorem tower_lower_bound g :
  (forall n, 2 ^ n <= g n) ->
  forall k, Nat.iter k (Nat.pow 2) 1 <= Nat.iter k g 1.
Proof.
  intros lower k. induction k as [|k ih]; [reflexivity |].
  change (2 ^ Nat.iter k (Nat.pow 2) 1 <= g (Nat.iter k g 1)).
  eapply Nat.le_trans; [apply Nat.pow_le_mono_r; [lia | exact ih] | apply lower].
Qed.

Print Assumptions above_powers.
Print Assumptions iterates.
Print Assumptions tower_lower_bound.
