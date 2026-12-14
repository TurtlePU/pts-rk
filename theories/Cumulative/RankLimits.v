From Stdlib Require Import PeanoNat Lia.
From PTSrk.Cumulative Require Export Polynomial.
From PTSrk.Cumulative Require Import GrowthControl.

Definition represents (judgment : Term nat 0 -> Term nat 0 -> Prop)
           i j (h : nat -> nat) :=
  exists f, judgment f (transform i j) /\ computes i j f h.

Lemma included i j h :
  represents (old ε) i j h -> represents (extended ε) i j h.
Proof. intros [f [tf e]]. exists f. split; [apply embed; exact tf | exact e]. Qed.

Theorem same_rank j h :
  represents (extended ε) j j h -> exists p, forall m, 0 < m -> h m = eval p m.
Proof.
  intros [f [tf e]]. destruct (polynomial_bound _ _ _ _ (Nat.le_refl j) tf e) as [p hp].
  exists p. intros m pos. specialize (hp m (or_introl pos)).
  unfold clock in hp. rewrite Nat.eqb_refl in hp. assumption.
Qed.

Theorem higher_output i j h : i < j ->
  represents (extended ε) i j h -> forall m, h m = h 0.
Proof.
  intros lt [f [tf e]].
  destruct (polynomial_bound _ _ _ _ (Nat.lt_le_incl i j lt) tf e) as [p hp].
  intro m. rewrite (hp m (or_intror lt)), (hp 0 (or_intror lt)).
  unfold clock. rewrite (proj2 (Nat.eqb_neq i j) ltac:(lia)). reflexivity.
Qed.

(** On positive inputs a nonconstant polynomial with nonnegative
    integer coefficients increases at every step. *)
Lemma polynomial_step p : (forall x, 0 < x -> eval p x = 0) \/
  (forall x, 0 < x -> eval p x = eval p 1 /\ 0 < eval p 1) \/
  (forall x y, 0 < x -> x < y -> 0 < eval p x /\ eval p x < eval p y).
Proof.
  induction p as [c | a ha b hb | a ha].
  - destruct c; [left | right; left]; cbn; intros; lia.
  - cbn [eval]. destruct ha as [a0 | [ac | ai]], hb as [b0 | [bc | bi]].
    + left. intros x hx. rewrite a0, b0 by lia. reflexivity.
    + right; left. intros x hx. specialize (bc x hx). rewrite a0, a0 by lia. lia.
    + right; right. intros x y hx hy. specialize (bi x y hx hy). rewrite !a0 by lia. lia.
    + right; left. intros x hx. specialize (ac x hx). rewrite !b0 by lia. lia.
    + right; left. intros x hx. specialize (ac x hx). specialize (bc x hx). lia.
    + right; right. intros x y hx hy. specialize (bi x y hx hy).
      pose proof (ac x hx). pose proof (ac y ltac:(lia)). lia.
    + right; right. intros x y hx hy. specialize (ai x y hx hy). rewrite !b0 by lia. lia.
    + right; right. intros x y hx hy. specialize (ai x y hx hy).
      pose proof (bc x hx). pose proof (bc y ltac:(lia)). lia.
    + right; right. intros x y hx hy. specialize (ai x y hx hy). specialize (bi x y hx hy). lia.
  - cbn [eval]. destruct ha as [a0 | [ac | ai]].
    + left. intros x hx. rewrite a0 by lia. apply Nat.mul_0_r.
    + right; right. intros x y hx hy. pose proof (ac x hx). pose proof (ac y ltac:(lia)). nia.
    + right; right. intros x y hx hy. specialize (ai x y hx hy). nia.
Qed.

Lemma positive_behavior i j h : i <= j -> represents (extended ε) i j h ->
  (forall x, 0 < x -> h x = h 1) \/ (forall x y, 0 < x -> x < y -> h x < h y).
Proof.
  intros le r. destruct (Nat.eq_dec i j) as [-> | ne].
  - destruct (same_rank _ _ r) as [p hp].
    destruct (polynomial_step p) as [zero | [fixed | grows]].
    + left. intros. rewrite !hp, !zero by lia. reflexivity.
    + left. intros. rewrite !hp by lia. apply fixed; assumption.
    + right. intros. rewrite !hp by lia. apply grows; assumption.
  - left. intros x _. rewrite (higher_output i j h ltac:(lia) r x).
    symmetry. apply (higher_output i j h ltac:(lia) r).
Qed.

Definition parity n := n mod 2.
Definition half n := n / 2.
Definition bits n := Nat.log2_up (S n).

Theorem parity_needs_drop i j :
  represents (extended ε) i j parity -> j < i.
Proof.
  intro h. destruct (Nat.le_gt_cases i j) as [le | lt]; [|assumption].
  destruct (positive_behavior i j parity le h) as [c | g].
  - specialize (c 2 ltac:(lia)). discriminate.
  - specialize (g 1 2 ltac:(lia) ltac:(lia)). change (1 < 0) in g. lia.
Qed.

Theorem half_needs_drop i j :
  represents (extended ε) i j half -> j < i.
Proof.
  intro h. destruct (Nat.le_gt_cases i j) as [le | lt]; [|assumption].
  destruct (positive_behavior i j half le h) as [c | g].
  - specialize (c 2 ltac:(lia)). discriminate.
  - specialize (g 2 3 ltac:(lia) ltac:(lia)). change (1 < 1) in g. lia.
Qed.

Theorem length_needs_drop i j :
  represents (extended ε) i j bits -> j < i.
Proof.
  intro h. destruct (Nat.le_gt_cases i j) as [le | lt]; [|assumption].
  destruct (positive_behavior i j bits le h) as [c | g].
  - specialize (c 2 ltac:(lia)). discriminate.
  - specialize (g 2 3 ltac:(lia) ltac:(lia)). change (2 < 2) in g. lia.
Qed.

Theorem original_limits i j :
  (represents (old ε) i j parity -> j < i) /\
  (represents (old ε) i j half -> j < i) /\
  (represents (old ε) i j bits -> j < i).
Proof.
  repeat split; intro h; apply included in h.
  - apply parity_needs_drop; assumption.
  - apply half_needs_drop; assumption.
  - apply length_needs_drop; assumption.
Qed.

Print Assumptions same_rank.
Print Assumptions higher_output.
Print Assumptions parity_needs_drop.
Print Assumptions half_needs_drop.
Print Assumptions length_needs_drop.
Print Assumptions original_limits.

(** One fixed power bounds the entire tail, including isolated spikes. *)
Lemma power_bound p : exists d N, forall n, N <= n -> eval p n <= n ^ d.
Proof.
  induction p as [c | a [d [A ha]] b [e [B hb]] | a [d [A ha]]].
  - exists 1, c. intros n hn. rewrite Nat.pow_1_r. exact hn.
  - exists (S (Nat.max d e)), (2 + A + B). intros n hn.
    specialize (ha n ltac:(lia)). specialize (hb n ltac:(lia)).
    pose proof (Nat.pow_le_mono_r n d (Nat.max d e) ltac:(lia) ltac:(lia)).
    pose proof (Nat.pow_le_mono_r n e (Nat.max d e) ltac:(lia) ltac:(lia)).
    cbn [eval Nat.pow]. nia.
  - exists (S d), A. intros n hn. cbn [eval Nat.pow].
    apply Nat.mul_le_mono_l, ha. assumption.
Qed.

Theorem eventual_bound j h : represents (extended ε) j j h ->
  exists d N, forall n, N <= n -> h n <= n ^ d.
Proof.
  intro hrep. destruct (same_rank j h hrep) as [p hp].
  destruct (power_bound p) as [d [N hn]]. exists d, (S N). intros n le.
  rewrite hp by lia. apply hn. lia.
Qed.

Theorem no_self_smash j :
  ~ represents (extended ε) j j (fun n => 2 ^ (bits n * bits n)).
Proof.
  intro r. destruct (eventual_bound j _ r) as [d [N upper]].
  set (n := S (N + 2 ^ d)).
  specialize (upper n ltac:(unfold n; lia)).
  pose proof (above_powers d n ltac:(unfold n; lia)) as strict.
  assert (w : width n <= bits n).
  { unfold width, bits. apply Nat.log2_up_le_mono. unfold n. lia. }
  assert (le : h n <= 2 ^ (bits n * bits n)).
  { unfold h. apply Nat.pow_le_mono_r; [lia | nia]. }
  exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ strict (Nat.le_trans _ _ _ le upper))).
Qed.

Print Assumptions eventual_bound.
Print Assumptions no_self_smash.
