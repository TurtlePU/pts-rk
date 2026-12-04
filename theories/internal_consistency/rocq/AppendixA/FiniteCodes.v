(** Standard external Ackermann codes for V_k. The unary H operation sends
    a code to the first complete rank containing all of its members. *)
From Stdlib Require Import Arith.PeanoNat Arith.Compare_dec Lists.List Lia.
Import ListNotations.

Fixpoint tower k := match k with 0 => 0 | S k => 2 ^ tower k end.
Definition member i a := Nat.testbit a i = true.
Definition subset a b := forall i, member i a -> member i b.

Lemma tower_step k : tower k < tower (S k).
Proof. cbn [tower]; apply Nat.pow_gt_lin_r; lia. Qed.
Lemma tower_mono i j : i <= j -> tower i <= tower j.
Proof. induction 1; [lia|pose proof (tower_step m); lia]. Qed.

Lemma low_bits x n : x < 2^n <-> forall i, member i x -> i < n.
Proof.
  destruct (Nat.eq_dec x 0) as [->|Hx].
  - split; [intros iHi i H; unfold member in H; rewrite Nat.bits_0 in H; discriminate|intro; pose proof (Nat.pow_nonzero 2 n); lia].
  - rewrite (Nat.log2_lt_pow2 x n ltac:(lia)). split.
    + intros H i Hi; destruct (le_lt_dec i (Nat.log2 x)); [lia|].
      unfold member in Hi; rewrite Nat.bits_above_log2 in Hi by lia; discriminate.
    + intro H; apply H, Nat.bit_log2, Hx.
Qed.

Lemma member_smaller i x : member i x -> i < x.
Proof.
  intro H. apply (proj1 (low_bits x x)); [apply Nat.pow_gt_lin_r; lia|exact H].
Qed.

Lemma subset_le a b : subset a b -> a <= b.
Proof.
  intro H. assert (E : Nat.land a b = a).
  { apply Nat.bits_inj. intro i; rewrite Nat.land_spec.
    destruct (Nat.testbit a i) eqn:Hi; cbn; [apply H, Hi|reflexivity]. }
  rewrite <- E; apply Nat.land_le_r.
Qed.

Fixpoint hull k a :=
  match k with
  | 0 => 0
  | S k => if a <? tower k then hull k a else Nat.ones (tower k)
  end.
Lemma hull_bound k a : a < tower k -> hull k a < tower k.
Proof.
  induction k; intro H; [inversion H|].
  cbn [hull]; destruct (a <? tower k) eqn:Hlow.
  - apply Nat.ltb_lt in Hlow. specialize (IHk Hlow); pose proof (tower_step k); lia.
  - rewrite Nat.ones_equiv; cbn [tower] in *; lia.
Qed.

Lemma hull_old k a : a < tower k -> hull (S k) a = hull k a.
Proof. intro H; cbn [hull]; now rewrite (proj2 (Nat.ltb_lt _ _) H). Qed.

Theorem hull_law k : forall a b, a < tower k ->
  (member b (hull k a) <-> exists z, member z a /\ subset b (hull k z)).
Proof.
  induction k as [|k IH]; intros a b Ha; [inversion Ha|].
  destruct (lt_dec a (tower k)) as [Hold|Hnew].
  - rewrite hull_old by exact Hold. rewrite (IH a b Hold). split;
      intros [z [Hz Hs]]; exists z; split; [exact Hz| |exact Hz|];
      pose proof (member_smaller _ _ Hz) as Hza;
      rewrite hull_old in * by lia; exact Hs.
  - assert (E : hull (S k) a = Nat.ones (tower k)).
    { cbn [hull]; rewrite (proj2 (Nat.ltb_ge a (tower k)) ltac:(lia)); reflexivity. }
    rewrite E. unfold member at 1.
    rewrite Nat.ones_spec_iff. split.
    + intro Hb. destruct k as [|k]; [inversion Hb|].
      assert (Hpos : 0 < a) by (pose proof (tower_step k); lia).
      pose (z := Nat.log2 a). assert (Hz : member z a) by (apply Nat.bit_log2; lia).
      assert (Hzhi : z < tower (S k)) by (apply (proj1 (low_bits a _) Ha); exact Hz).
      cbn [tower] in Hnew. assert (Hzlo : tower k <= z) by (apply (proj1 (Nat.log2_le_pow2 _ _ Hpos)); lia).
      exists z; split; [exact Hz|]. rewrite hull_old by exact Hzhi.
      cbn [hull]; rewrite (proj2 (Nat.ltb_ge _ _) Hzlo).
      intros i Hi. apply Nat.ones_spec_iff. apply (proj1 (low_bits b _) Hb), Hi.
    + intros [z [Hz Hsub]]. assert (Hzlo : z < tower k) by
        (apply (proj1 (low_bits a _) Ha); exact Hz).
      rewrite hull_old in Hsub by exact Hzlo.
      pose proof (subset_le _ _ Hsub); pose proof (hull_bound _ _ Hzlo); lia.
Qed.

(** Separation and the finite von Neumann ordinals, at code level. *)
Fixpoint mask (pick : nat -> bool) n :=
  match n with
  | 0 => 0
  | S k => if pick k then Nat.setbit (mask pick k) k else mask pick k
  end.

Lemma mask_spec pick n i : member i (mask pick n) <-> i < n /\ pick i = true.
Proof.
  induction n as [|k IH]; [cbn; unfold member; rewrite Nat.bits_0; intuition lia|].
  cbn [mask]. destruct (pick k) eqn:Hk.
  - unfold member; rewrite Nat.setbit_eqb, Bool.orb_true_iff, Nat.eqb_eq.
    fold (member i (mask pick k)). rewrite IH. destruct (Nat.eq_dec k i) as [->|Hne]; intuition (congruence || lia).
  - rewrite IH. destruct (Nat.eq_dec i k); [subst; intuition congruence|intuition lia].
Qed.

Fixpoint ordinal n := match n with 0 => 0 | S k => Nat.setbit (ordinal k) (ordinal k) end.
Lemma ordinal_succ n z : member z (ordinal (S n)) <-> z = ordinal n \/ member z (ordinal n).
Proof.
  cbn [ordinal]; unfold member; rewrite Nat.setbit_eqb, Bool.orb_true_iff, Nat.eqb_eq; intuition congruence.
Qed.
Lemma ordinal_bound n : ordinal n < tower (S n).
Proof.
  induction n as [|n IH]; [exact (Nat.lt_0_succ 0)|].
  apply (proj2 (low_bits _ _)). intros i H; apply ordinal_succ in H as [->|H]; [exact IH|].
  exact (Nat.lt_trans _ _ _ (member_smaller _ _ H) IH).
Qed.
Print Assumptions hull_law.
Print Assumptions mask_spec.
Print Assumptions ordinal_bound.
