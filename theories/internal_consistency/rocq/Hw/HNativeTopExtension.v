(** A finite extension of a partial recursive relation.

    The state type may contain all parameters, the recursion index, and its
    result.  Depth measures available room above the result.  The invariant
    permits a strict-growth fact to depend on the recursive input (as it does
    for doubling a positive value).  Everything here is ordinary finite
    induction in the metatheory; no object-theory induction is assumed. *)
From Stdlib Require Import Arith.PeanoNat Lia.
Unset Implicit Arguments.

Definition hnt_lift (X : Type) (base : X -> Prop) (step : X -> X -> Prop)
    (relation : X -> Prop) (x : X) : Prop :=
  base x \/ exists y, step x y /\ relation y.

Fixpoint hnt_iterate (X : Type) (base : X -> Prop) (step : X -> X -> Prop)
    (seed : X -> Prop) (n : nat) : X -> Prop :=
  match n with
  | 0 => seed
  | S k => hnt_lift X base step (hnt_iterate X base step seed k)
  end.

Theorem hnt_lift_monotone X base step (p q : X -> Prop) :
  (forall x, p x -> q x) ->
  forall x, hnt_lift X base step p x -> hnt_lift X base step q x.
Proof.
  intros H x [Hbase|[y [Hstep Hp]]]; [left; exact Hbase|].
  right. exists y. split; [exact Hstep|now apply H].
Qed.

Theorem hnt_iterate_invariant X base step seed (invariant : X -> Prop) :
  (forall x, seed x -> invariant x) ->
  (forall x, base x -> invariant x) ->
  (forall x y, step x y -> invariant y -> invariant x) ->
  forall n x, hnt_iterate X base step seed n x -> invariant x.
Proof.
  intros Hseed Hbase Hstep n. induction n as [|n IH]; intros x Hx.
  - exact (Hseed x Hx).
  - destruct Hx as [Hx|[y [Hxy Hy]]].
    + exact (Hbase x Hx).
    + exact (Hstep x y Hxy (IH y Hy)).
Qed.

Theorem hnt_iterate_increasing X base step seed :
  (forall x, seed x -> hnt_lift X base step seed x) ->
  forall n x, hnt_iterate X base step seed n x ->
    hnt_iterate X base step seed (S n) x.
Proof.
  intros Hseed n. induction n as [|n IH].
  - exact Hseed.
  - exact (hnt_lift_monotone X base step _ _ IH).
Qed.

Theorem hnt_iterate_compress X base step seed (invariant : X -> Prop)
    (depth : nat -> X -> Prop) (room : nat) :
  (forall n x, hnt_iterate X base step seed n x -> invariant x) ->
  (forall n x y, step x y -> invariant y -> depth n x -> depth (S n) y) ->
  (forall x, hnt_lift X base step seed x -> depth room x -> seed x) ->
  forall n k, n + k = room -> forall x,
    hnt_iterate X base step seed (S n) x -> depth k x ->
    hnt_iterate X base step seed n x.
Proof.
  intros Hinv Hdepth Hseed n. induction n as [|n IH]; intros k Hsum x Hx Hd.
  - cbn in Hsum. subst k. exact (Hseed x Hx Hd).
  - destruct Hx as [Hb|[y [Hxy Hy]]].
    + left. exact Hb.
    + right. exists y. split; [exact Hxy|].
      apply (IH (S k)); [lia|exact Hy|].
      exact (Hdepth k x y Hxy (Hinv (S n) y Hy) Hd).
Qed.

Theorem hnt_iterate_stable X base step seed (invariant : X -> Prop)
    (depth : nat -> X -> Prop) (room : nat) :
  (forall x, depth 0 x) ->
  (forall x, seed x -> hnt_lift X base step seed x) ->
  (forall n x, hnt_iterate X base step seed n x -> invariant x) ->
  (forall n x y, step x y -> invariant y -> depth n x -> depth (S n) y) ->
  (forall x, hnt_lift X base step seed x -> depth room x -> seed x) ->
  forall x, hnt_iterate X base step seed room x <->
    hnt_lift X base step (hnt_iterate X base step seed room) x.
Proof.
  intros Hzero Hup Hinv Hdepth Hseed x. split.
  - exact (hnt_iterate_increasing X base step seed Hup room x).
  - intro Hx. apply (hnt_iterate_compress X base step seed invariant depth room
      Hinv Hdepth Hseed room 0); [lia|exact Hx|apply Hzero].
Qed.

Theorem hnt_iterate_map X base step (seed target : X -> Prop) :
  (forall x, seed x -> target x) ->
  (forall x, hnt_lift X base step target x -> target x) ->
  forall n x, hnt_iterate X base step seed n x -> target x.
Proof.
  intros Hseed Hstep n. induction n as [|n IH]; intros x Hx.
  - exact (Hseed x Hx).
  - apply Hstep. exact (hnt_lift_monotone X base step _ _ IH x Hx).
Qed.

Print Assumptions hnt_iterate_compress.
Print Assumptions hnt_iterate_stable.
Print Assumptions hnt_iterate_map.
