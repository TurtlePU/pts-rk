(** Extract two witnesses directly from a bounded numerical matrix. A
    computation history can be one of the outputs. The decoder only needs
    to be correct on accepted histories. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool.
From Hw Require Import Theories Hilbert EAInterpretation FullNATInterpretation.
From Pi1Limits Require SecondOrderTests SecondOrderReplay DirectNumbers.
From Pi1Limits Require Import SecondOrderNumbers.
Unset Implicit Arguments.
Local Open Scope nat_scope.
Module T := SecondOrderTests.
Module R := SecondOrderReplay.

Definition env a b c w :=
  push (num w) (push (num c) (push (num b) (push (num a) (fun _ : nat => num 0)))).
Definition accepts q a b c w := T.decide (env a b c w) q.
Definition plain : test := fun _ _ _ _ => false.

Theorem realize q (d : R.proof (R.two_inputs (T.encode q))) a b :
  exists c w, accepts q a b c w = true.
Proof.
  set (B := exists c w, accepts q a b c w=true).
  pose (all := R.replay B plain _ d (fun _ : nat => num 0)).
  pose (second := proj1 (numbers B plain _ _) all a).
  pose (answers := proj1 (numbers B plain _ _) second b).
  apply (proj1 (exists_number B plain _ _) answers). intros [c inner].
  apply (proj1 (exists_number B plain _ _) inner). intros [w seen].
  pose proof (T.evaluate B plain q (env a b c w)) as read.
  fold (accepts q a b c w) in read.
  destruct (accepts q a b c w) eqn:ok; [now exists c,w|exact (read seen)].
Qed.
Theorem three q (d : R.proof (R.three_inputs (T.encode q))) a b c :
  exists w, accepts q a b c w=true.
Proof.
  set (B := exists w, accepts q a b c w=true).
  pose (all := R.replay B plain _ d (fun _ : nat => num 0)).
  pose (second := proj1 (numbers B plain _ _) all a).
  pose (third := proj1 (numbers B plain _ _) second b).
  pose (answers := proj1 (numbers B plain _ _) third c).
  apply (proj1 (exists_number B plain _ _) answers). intros [w seen].
  pose proof (T.evaluate B plain q (env a b c w)) as read.
  fold (accepts q a b c w) in read.
  destruct (accepts q a b c w) eqn:ok; [now exists w|exact (read seen)].
Qed.

Theorem original two q (d : R.proof (R.two_inputs (T.encode q)))
    (margin packet : nat -> nat -> nat)
    (decodes : forall a b c w, accepts q a b c w=true ->
      DirectNumbers.test two (N.of_nat a) (N.of_nat b) (margin c w) (packet c w)=true) :
  DirectNumbers.produces two.
Proof.
  apply DirectNumbers.compile. intros a b.
  destruct (realize q d (N.to_nat a) (N.to_nat b)) as (c & w & ok).
  exists (margin c w),(packet c w). specialize (decodes _ _ _ _ ok).
  now rewrite !N2Nat.id in decodes.
Qed.
Print Assumptions realize.
Print Assumptions three.
Print Assumptions original.
