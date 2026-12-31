From Stdlib Require Import Arith.PeanoNat List Bool Lia.
Import ListNotations.

(** A bank has lanes 0 through n-1.  A round reads only the old bank,
    then lane i writes cell i of the new bank.  Range sums here are
    specifications; the round uses at most two indexed reads. *)
Definition bank := nat -> nat.

Fixpoint prefix (input : bank) n :=
  match n with 0 => 0 | S i => prefix input i + input i end.

Lemma prefix_mono input i j : i <= j -> prefix input i <= prefix input j.
Proof. induction 1; simpl; lia. Qed.

Definition scan_round (distance : nat) (old : bank) : bank :=
  fun i => if distance <=? i then old i + old (i-distance) else old i.

Fixpoint scan (input : bank) rounds : bank :=
  match rounds with 0 => input
  | S r => scan_round (2^r) (scan input r)
  end.

Theorem scan_segment input rounds i :
  scan input rounds i =
  prefix input (S i) - prefix input (S i - 2^rounds).
Proof.
  revert i; induction rounds as [|r IH]; intros i.
  - simpl; rewrite Nat.sub_0_r; lia.
  - cbn [scan]; unfold scan_round.
    destruct (2^r <=? i) eqn:B.
    + apply Nat.leb_le in B; rewrite !IH.
      replace (S (i-2^r)) with (S i-2^r) by lia.
      replace (S i-2^r-2^r) with (S i-2^(S r)) by (rewrite Nat.pow_succ_r'; lia).
      pose proof (prefix_mono input (S i - 2^r) (S i) ltac:(lia)).
      pose proof (prefix_mono input (S i - 2^(S r)) (S i - 2^r)
        ltac:(rewrite Nat.pow_succ_r'; lia)); lia.
    + apply Nat.leb_gt in B; rewrite IH.
      replace (S i - 2^r) with 0 by lia.
      replace (S i - 2^(S r)) with 0 by (rewrite Nat.pow_succ_r'; lia); reflexivity.
Qed.

Definition scan_depth n := S (Nat.log2 n).

Lemma covers n : n <= 2^scan_depth n.
Proof.
  destruct n as [|n]; [lia|].
  pose proof (Nat.log2_spec (S n) ltac:(lia)).
  unfold scan_depth; lia.
Qed.

Theorem scan_inclusive input n i : i < n ->
  scan input (scan_depth n) i = prefix input (S i).
Proof.
  intros I; rewrite scan_segment.
  pose proof (covers n); replace (S i-2^scan_depth n) with 0 by lia.
  simpl; lia.
Qed.

Definition before (inclusive : bank) i :=
  match i with 0 => 0 | S j => inclusive j end.

Lemma scan_exclusive input n i : i <= n ->
  before (scan input (scan_depth n)) i = prefix input i.
Proof. destruct i; simpl; auto; intros; now apply scan_inclusive. Qed.

Lemma round_addresses n d i : i < n ->
  i < n /\ (d <= i -> i-d < n).
Proof. lia. Qed.

(** Primitive instruction trace of a lane, including the comparison that
    selects its arm.  A synchronous stage has one private result address
    per lane. Reads on different lanes may share addresses. *)
Inductive op :=
| Read (address : nat) | Write (address : nat)
| Le | Sub | Add.
Definition scan_trace d i :=
  if d <=? i then [Le; Read i; Sub; Read (i-d); Add; Write i]
  else [Le; Read i; Write i].

Lemma scan_trace_cost d i : length (scan_trace d i) <= 6.
Proof. unfold scan_trace; destruct (d <=? i); simpl; lia. Qed.

Fixpoint volume (cost : nat -> nat) n :=
  match n with 0 => 0 | S i => volume cost i + cost i end.

Lemma volume_bound (cost : nat -> nat) n b :
  (forall i, i < n -> cost i <= b) -> volume cost n <= n*b.
Proof. induction n; simpl; [lia|]; intro H; specialize (IHn ltac:(intros; apply H; lia));
  specialize (H n ltac:(lia)); lia. Qed.

Fixpoint scan_work n r :=
  match r with 0 => 0 | S t => scan_work n t +
    volume (fun i => length (scan_trace (2^t) i)) n end.

Theorem scan_work_bound n r : scan_work n r <= 6*n*r.
Proof.
  induction r; simpl; [lia|].
  pose proof (volume_bound (fun i => length (scan_trace (2^r) i)) n 6
      ltac:(intros; apply scan_trace_cost)); nia.
Qed.

Fixpoint max_cost (cost : nat -> nat) n :=
  match n with 0 => 0 | S i => Nat.max (max_cost cost i) (cost i) end.
Lemma max_cost_bound (cost : nat -> nat) n b :
  (forall i, i < n -> cost i <= b) -> max_cost cost n <= b.
Proof.
  induction n; simpl; [lia|]; intro H; apply Nat.max_lub; [apply IHn|]; apply H || intros; auto with arith.
Qed.

Fixpoint scan_span n r :=
  match r with 0 => 0 | S t => scan_span n t +
    max_cost (fun i => length (scan_trace (2^t) i)) n end.

Theorem scan_span_bound n r : scan_span n r <= 6*r.
Proof.
  induction r; simpl; [lia|].
  pose proof (max_cost_bound (fun i => length (scan_trace (2^r) i)) n 6
      ltac:(intros; apply scan_trace_cost)); lia.
Qed.

(** A packed binary digit; stable partition computes each output address
    from two reads of the scanned zero indicators. *)
Definition zeros (digit : nat -> bool) i := if digit i then 0 else 1.
Definition rank0 digit i := prefix (zeros digit) i.
Definition rank1 digit i := i - rank0 digit i.

Lemma rank0_step digit i : rank0 digit (S i) =
  rank0 digit i + if digit i then 0 else 1.
Proof. reflexivity. Qed.

Lemma rank0_bound digit i : rank0 digit i <= i.
Proof. induction i; [reflexivity|]; rewrite rank0_step; destruct (digit i); lia. Qed.

Lemma rank1_step digit i : rank1 digit (S i) =
  rank1 digit i + if digit i then 1 else 0.
Proof. unfold rank1; rewrite rank0_step; pose proof (rank0_bound digit i); destruct (digit i); lia. Qed.

Lemma ranks_mono digit i j : i <= j ->
  rank0 digit i <= rank0 digit j /\ rank1 digit i <= rank1 digit j.
Proof.
  induction 1; [lia|]; rewrite rank0_step, rank1_step; destruct (digit m); lia.
Qed.

Definition destination n (digit : nat -> bool) i :=
  if digit i then rank0 digit n + rank1 digit i else rank0 digit i.

Definition scatter_address n digit i :=
  let counts := scan (zeros digit) (scan_depth n) in
  if digit i then before counts n + (i-before counts i) else before counts i.

Theorem scatter_address_correct n digit i : i < n ->
  scatter_address n digit i = destination n digit i.
Proof.
  intros I; unfold scatter_address, destination, rank1, rank0;
    rewrite !scan_exclusive by lia; reflexivity.
Qed.

Lemma two_ranges n (digit : nat -> bool) i : i < n ->
  if digit i then rank0 digit n <= destination n digit i < n
  else destination n digit i < rank0 digit n.
Proof.
  intros I; unfold destination.
  pose proof (ranks_mono digit (S i) n ltac:(lia)) as [Z O].
  rewrite rank0_step in Z; rewrite rank1_step in O.
  unfold rank1 at 2 in O.
  destruct (digit i); lia.
Qed.

Lemma same_part_order n digit i j :
  i < j -> digit i = digit j -> destination n digit i < destination n digit j.
Proof.
  intros L E; pose proof (ranks_mono digit (S i) j ltac:(lia)) as [Z O].
  rewrite rank0_step in Z; rewrite rank1_step in O.
  unfold destination; rewrite <- E; destruct (digit i); lia.
Qed.

Theorem exclusive_scatter n digit i j : i < n -> j < n ->
  scatter_address n digit i = scatter_address n digit j -> i=j.
Proof.
  intros I J; rewrite !scatter_address_correct by lia.
  pose proof (two_ranges n digit i I) as RI.
  pose proof (two_ranges n digit j J) as RJ.
  destruct (Bool.bool_dec (digit i) (digit j)) as [E|D].
  - destruct (Nat.lt_trichotomy i j) as [L|[->|L]]; auto.
    + pose proof (same_part_order n digit i j L E); lia.
    + pose proof (same_part_order n digit j i L (eq_sym E)); lia.
  - destruct (digit i), (digit j); intuition lia.
Qed.
