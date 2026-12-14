From Stdlib Require Import Arith.PeanoNat List Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals PairSchedule BlockNames.

(** The two ranges can occur in different arrays of the checker. Concatenate
    those arrays for naming; the ranges have already been checked to be
    wholly inside their respective arrays. The argument and candidate may
    have different sizes, which is an immediate rejection. *)
Definition argument_test text arg_start arg_len value_start value_len :=
  arg_len = value_len /\ two_blocks text arg_start value_start value_len.

Theorem preprocessed_pair b T : closed 0 T ->
  let a := indexed_pair b T in
  (forall v, accepts a v <-> substitute 0 v b = T) /\
  (let row := body_row (pattern 0 b) in
   5 * vertices row <= 20 * size b /\ 5 * levels row = 5 * S (Nat.log2_up (size b))) /\
  (forall p V, a = required p V -> first 0 b = Some p /\ subtree T p = Some V /\
     closed 0 V /\ forall text i j v,
       i+size v <= length text -> j+size V <= length text ->
       slice text i (size v) = prefix v -> slice text j (size V) = prefix V ->
       (argument_test text i (size v) j (size V) <-> substitute 0 v b = T)).
Proof.
  intro C; cbv zeta; rewrite indexed_pair_agrees.
  destruct (one_test_per_pair b T C) as [A K]; split; [exact A|].
  split; [apply pair_schedule|]; intros p V H.
  destruct (K _ _ H) as [F [S Vclosed]]; split; [exact F|]; split; [exact S|].
  split; [exact Vclosed|]; intros text i j v I J L R.
  specialize (A v); rewrite H in A; simpl in A; rewrite <- A.
  unfold argument_test; split.
  - intros [E M]; rewrite <- E in M; apply two_blocks_exact in M;
      try (destruct v; simpl; lia); try lia.
    apply prefix_inj; rewrite <- L, <- R, <- E; exact M.
  - intros ->; split; [reflexivity|]; apply two_blocks_exact; auto.
    + destruct V; simpl; lia.
    + now rewrite L,R.
Qed.
