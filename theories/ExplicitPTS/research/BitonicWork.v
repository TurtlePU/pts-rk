From Stdlib Require Import Arith.PeanoNat Lia setoid_ring.ArithRing.
From PTSrk.ExplicitPTS Require Import NetControl NetBits Serial.

(** Each of the [h+1] naming levels runs at most [per_level] physical
    sorts on a bank of height [h].  The [wide_passes] whole-file sorts
    use height [H] and may carry one record per token and level. *)
Definition stacked_work w h H per_level wide_passes :=
  per_level * (h+1) * sort_work w h + wide_passes * sort_work w H.

Definition sort_factor key_factor padding per_level wide_passes :=
  (per_level + 9 * padding * wide_passes) * (5 * key_factor + 20).

Theorem stacked_sort_work w h H key_factor padding per_level wide_passes :
  w <= key_factor * (h+1) ->
  H <= 2*h+2 ->
  2^H <= padding * (h+1) * 2^h ->
  stacked_work w h H per_level wide_passes <=
    sort_factor key_factor padding per_level wide_passes * 2^h * (h+1)^4.
Proof.
  intros W Height Capacity.
  set (l := h+1).
  assert (Word : 5*w+20 <= (5*key_factor+20)*l) by (unfold l; nia).
  assert (Levels : H+1 <= 3*l) by (unfold l; lia).
  assert (sort_limit : forall d, sort_work w d <=
    (d+1)*(d+1)*(5*w+20)*2^d).
  { intro d; pose proof (proj2 (sort_budget w d)); lia. }
  assert (Narrow : sort_work w h <= l*l*((5*key_factor+20)*l)*2^h).
  { eapply Nat.le_trans; [apply sort_limit|].
    apply Nat.mul_le_mono_r, Nat.mul_le_mono_l, Word. }
  assert (Wide : sort_work w H <=
    (3*l)*(3*l)*((5*key_factor+20)*l)*(padding*l*2^h)).
  { eapply Nat.le_trans; [apply sort_limit|].
    repeat apply Nat.mul_le_mono; assumption. }
  unfold stacked_work, sort_factor; fold l.
  eapply Nat.le_trans.
  - apply Nat.add_le_mono; apply Nat.mul_le_mono_l; [exact Narrow|exact Wide].
  - apply Nat.eq_le_incl; cbn [Nat.pow]; ring.
Qed.

(** [q] words of [NetBits.width multiplier q] bits. A fixed bank-padding
    factor and height factor allow the naming arrays to exceed [q]
    cells and their addresses to exceed the file's width by constants. *)
Theorem serial_sort_work q multiplier h H w key_factor padding
    lane_factor height_factor per_level wide_passes :
  0 < multiplier ->
  2^h <= lane_factor * q ->
  h+1 <= height_factor * NetBits.exponent q ->
  w <= key_factor * (h+1) ->
  H <= 2*h+2 ->
  2^H <= padding * (h+1) * 2^h ->
  stacked_work w h H per_level wide_passes <=
    (sort_factor key_factor padding per_level wide_passes *
     lane_factor * height_factor^4) * Serial.bits multiplier q *
    (NetBits.exponent q)^3.
Proof.
  intros Positive Lanes Height W BigHeight WideCapacity.
  set (width := NetBits.exponent q) in *.
  change (Serial.bits multiplier q) with (q*(multiplier*width)).
  set (n := q*(multiplier*width)).
  eapply Nat.le_trans; [apply stacked_sort_work; eassumption|].
  set (k := sort_factor key_factor padding per_level wide_passes).
  eapply Nat.le_trans with (m := k * (lane_factor*q) * (height_factor*width)^4).
  - apply Nat.mul_le_mono.
    + now apply Nat.mul_le_mono_l.
    + now apply Nat.pow_le_mono_l.
  - assert (Bits : q*width <= n).
    { unfold n; assert (width <= multiplier*width) by nia.
      now apply Nat.mul_le_mono_l. }
    replace (k*(lane_factor*q)*(height_factor*width)^4)
      with ((k*lane_factor*height_factor^4)*(q*width)*width^3) by (cbn [Nat.pow]; ring).
    now apply Nat.mul_le_mono_r, Nat.mul_le_mono_l.
Qed.

Print Assumptions stacked_sort_work.
Print Assumptions serial_sort_work.
