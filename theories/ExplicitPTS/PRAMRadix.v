From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Sorted Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import PRAMScan.
Import ListNotations.

(** The list gives the contents of a random-access bank. The filter
    expression specifies the new contents after a synchronous scatter;
    [scatter_writes_partition] proves this expression realizes every
    actual write to the destination computed by the scan. *)
Definition partition_bank (bit : nat -> bool) (xs : list nat) :=
  filter (fun x => negb (bit x)) xs ++ filter bit xs.

Lemma partition_perm bit xs : Permutation xs (partition_bank bit xs).
Proof.
  induction xs as [|x xs IH]; [constructor|].
  unfold partition_bank in *; simpl; destruct (bit x); simpl.
  - eapply Permutation_trans; [apply perm_skip; exact IH|apply Permutation_middle].
  - now apply perm_skip.
Qed.

Definition lane_bit (bit : nat -> bool) (xs : list nat) i := bit (nth i xs 0).

Lemma prefix_shift input n :
  prefix input (S n) = input 0 + prefix (fun i => input (S i)) n.
Proof. induction n; cbn [prefix] in *; lia. Qed.

Lemma rank0_left bit xs ys :
  rank0 (lane_bit bit (xs++ys)) (length xs) =
  length (filter (fun x => negb (bit x)) xs).
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  cbn [length app]; unfold rank0; rewrite prefix_shift.
  change ((if bit x then 0 else 1) + rank0 (lane_bit bit (xs++ys)) (length xs) = length (filter (fun x => negb (bit x)) (x::xs))).
  rewrite IH; simpl; destruct (bit x); reflexivity || lia.
Qed.

Lemma partition_counts (bit : nat -> bool) xs :
  length (filter (fun x => negb (bit x)) xs) + length (filter bit xs) = length xs.
Proof.
  pose proof (Permutation_length (partition_perm bit xs)) as E.
  unfold partition_bank in E; rewrite length_app in E; lia.
Qed.

Theorem scatter_writes_partition bit xs i x :
  nth_error xs i = Some x ->
  nth_error (partition_bank bit xs)
    (scatter_address (length xs) (lane_bit bit xs) i) = Some x.
Proof.
  intros E; assert (I : i < length xs) by (apply nth_error_Some; congruence).
  rewrite scatter_address_correct by assumption; unfold destination.
  replace (lane_bit bit xs i) with (bit x)
    by (unfold lane_bit; erewrite nth_error_nth by exact E; reflexivity).
  apply nth_error_split in E as (a & b & -> & <-).
  unfold partition_bank; rewrite !filter_app.
  assert (T : rank0 (lane_bit bit (a++x::b)) (length (a++x::b)) =
    length (filter (fun x => negb (bit x)) (a++x::b))).
  { pose proof (rank0_left bit (a++x::b) []) as H; now rewrite app_nil_r in H. }
  destruct (bit x) eqn:B.
  - rewrite T; rewrite <- (filter_app (fun x => negb (bit x))).
    rewrite nth_error_app2 by lia; rewrite Nat.add_comm, Nat.add_sub.
    unfold rank1; rewrite rank0_left.
    replace (length a - length (filter (fun x => negb (bit x)) a)) with
      (length (filter bit a)) by (pose proof (partition_counts bit a); lia).
    rewrite nth_error_app2 by lia; rewrite Nat.sub_diag; simpl; now rewrite B.
  - rewrite rank0_left; rewrite <- app_assoc.
    rewrite nth_error_app2 by lia; rewrite Nat.sub_diag; simpl; now rewrite B.
Qed.

Lemma filter_sorted_change {A} (R S : A -> A -> Prop) p xs :
  StronglySorted R xs ->
  (forall x y, p x = true -> p y = true -> R x y -> S x y) ->
  StronglySorted S (filter p xs).
Proof.
  intros H F; induction H as [|x xs H IH All]; simpl; [constructor|].
  destruct (p x) eqn:P; auto; constructor; auto.
  apply Forall_forall; intros y Y; apply filter_In in Y as [Y Q].
  apply F; auto. now apply (proj1 (Forall_forall _ _) All).
Qed.

Lemma sorted_join {A} (R : A -> A -> Prop) xs ys :
  StronglySorted R xs -> StronglySorted R ys ->
  (forall x y, In x xs -> In y ys -> R x y) -> StronglySorted R (xs++ys).
Proof.
  intros L G; induction L as [|x xs L IH F]; simpl; intros C; auto.
  constructor.
  - apply IH; intros; apply C; simpl; auto.
  - apply Forall_app; split; auto; apply Forall_forall; intros; apply C; simpl; auto.
Qed.

Definition low r x := x mod 2^r.
Definition ordered (key : nat -> nat) := StronglySorted (fun x y => key x <= key y).

Lemma low_next r x :
  low (S r) x = low r x + if Nat.testbit x r then 2^r else 0.
Proof.
  unfold low; rewrite Nat.pow_succ_r', Nat.mul_comm, Nat.Div0.mod_mul_r.
  destruct (Nat.testbit x r) eqn:B.
  - apply Nat.testbit_true in B; rewrite B; lia.
  - apply Nat.testbit_false in B; rewrite B; lia.
Qed.

Lemma bit_order r xs : ordered (low r) xs ->
  ordered (low (S r)) (partition_bank (fun x => Nat.testbit x r) xs).
Proof.
  intro H; unfold partition_bank; apply sorted_join.
  - eapply filter_sorted_change; [exact H|]; intros x y X Y L.
    apply Bool.negb_true_iff in X, Y; cbn beta in L; rewrite !low_next, X, Y; lia.
  - eapply filter_sorted_change; [exact H|]; intros x y X Y L.
    cbn beta in L; rewrite !low_next, X, Y; lia.
  - intros x y X Y; apply filter_In in X, Y.
    destruct X as [_ X], Y as [_ Y]; apply Bool.negb_true_iff in X.
    rewrite !low_next, X, Y; unfold low.
    pose proof (Nat.mod_upper_bound x (2^r) (Nat.pow_nonzero 2 r ltac:(lia))); lia.
Qed.

Fixpoint radix (w : nat) (xs : list nat) : list nat :=
  match w with 0 => xs
  | S r => partition_bank (fun x => Nat.testbit x r) (radix r xs) end.

Theorem radix_permutation w xs : Permutation xs (radix w xs).
Proof.
  induction w; simpl; [apply Permutation_refl|].
  eapply Permutation_trans; [exact IHw|apply partition_perm].
Qed.

Theorem radix_order w xs : ordered (low w) (radix w xs).
Proof.
  induction w; simpl; [|now apply bit_order].
  induction xs; constructor; auto; apply Forall_forall; intros y Y; change (a mod 1 <= y mod 1).
  rewrite !Nat.mod_1_r; lia.
Qed.

Theorem radix_sorted w xs : Forall (fun x => x < 2^w) xs ->
  ordered (fun x => x) (radix w xs).
Proof.
  intros B; pose proof (radix_order w xs) as O.
  assert (B' : Forall (fun x => x < 2^w) (radix w xs)).
  { eapply Permutation_Forall; [apply radix_permutation|exact B]. }
  clear B; revert B'; unfold ordered in O; induction O as [|x ys O IH F]; intro B'; constructor.
  - inversion B'; subst; apply IH; assumption.
  - inversion B' as [|? ? X Y]; subst. apply Forall_forall; intros y I.
    apply (proj1 (Forall_forall _ _) Y) in I as BY.
    apply (proj1 (Forall_forall _ _) F) in I.
    unfold low in I; now rewrite !Nat.mod_small in I by assumption.
Qed.
