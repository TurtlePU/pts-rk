(** Split a code strictly past any finite list of numeral bounds, away from
    every power of two and every complete-rank mask. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From AppendixA Require FiniteCodes.
From HierarchyTest Require Standard Readback Arithmetic.
Local Abbreviation tower := FiniteCodes.tower.

Definition code (k:nat) := 4 * (S k) + 2.
Lemma past k : k < code k /\ 5 < code k.
Proof. unfold code;lia. Qed.

Lemma power_gap k m : code k <> 2^m /\ S (code k) <> 2^m.
Proof.
 destruct m as [|[|m]];unfold code;cbn [Nat.pow];lia.
Qed.
Lemma tower_gap k m : code k <> tower m /\ S (code k) <> tower m.
Proof. destruct m;[cbn;unfold code;lia|apply power_gap]. Qed.

Theorem rank_gap k : code k < Readback.rank (code k).
Proof.
 destruct (Standard.hull_total (code k)) as [m [[_ bound] eqn]].
 change (S (Readback.rank (code k)) = tower (S m)) in eqn.
 pose proof (proj2 (tower_gap k (S m)));lia.
Qed.

Lemma rank_inside k : Readback.rank (code k) < tower (code k).
Proof.
 set(N:=code k).
 assert (lower : N < tower N).
 { pose proof (Arithmetic.height_le N); assert (diff:N <> tower N) by exact (proj1(tower_gap k N));lia. }
 rewrite (Readback.rank_at N N lower). now apply FiniteCodes.hull_bound.
Qed.

Print Assumptions power_gap.
Print Assumptions rank_gap.
Print Assumptions rank_inside.
