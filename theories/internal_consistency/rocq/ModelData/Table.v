(** Two concrete finite relations with a common divisibility period. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From Uniform Require Import FiniteTable.
From AppendixA Require FiniteCodes.
Import ListNotations.

Definition size k := FiniteCodes.tower (S k).
Definition top k := Nat.pred (size k).
Lemma top_spec k x : x <= top k <-> x < size k.
Proof. unfold top, size; pose proof (FiniteCodes.tower_step k); lia. Qed.

Definition address_limit k := address (top k) (top k).
Definition period k := factorial (address_limit k).
Definition keys_for k (test : nat -> nat -> bool) :=
  let xs := seq 0 (size k) in
  flat_map (fun i => map (address i) (filter (test i) xs)) xs.
Definition payload k test := pack (period k) (keys_for k test).

Lemma cell k test i j :
  In (address i j) (keys_for k test) <-> i < size k /\ j < size k /\ test i j = true.
Proof.
  unfold keys_for. rewrite in_flat_map. split.
  - intros [x [X row]]. apply in_map_iff in row as [y [eqn Y]].
    apply address_inj in eqn as [-> ->]. apply filter_In in Y as [Y ok].
    apply in_seq in X,Y; repeat split; auto; lia.
  - intros [I [J ok]]. exists i; split; [apply in_seq; lia|].
    apply in_map, filter_In; split; [apply in_seq; lia | exact ok].
Qed.

Lemma addresses_fit k test :
  Forall (fun p => p <= address_limit k) (keys_for k test).
Proof.
  apply Forall_forall. intros p P. apply in_flat_map in P as [i [I P]].
  apply in_map_iff in P as [j [<- J]]. apply filter_In in J as [J _].
  apply in_seq in I,J. assert (i <= top k) by (apply top_spec; lia).
  assert (j <= top k) by (apply top_spec; lia).
  unfold address_limit,address; nia.
Qed.

Theorem read k test i j (I : i < size k) (J : j < size k) :
  Nat.divide (divisor (period k) (address i j)) (payload k test) <-> test i j = true.
Proof.
  unfold payload. rewrite (read_pack _ (address_limit k)).
  - rewrite cell; tauto.
  - apply factorial_positive.
  - apply top_spec in I,J. unfold address_limit,address; nia.
  - intros; apply factorial_multiple; assumption.
  - apply addresses_fit.
Qed.

Definition memberb i j := Nat.testbit j i.
Definition hierb k i j := j =? FiniteCodes.hull (S k) i.
Definition membership k := payload k memberb.
Definition hierarchy k := payload k (hierb k).

Lemma key_count k test : length (keys_for k test) <= size k * size k.
Proof.
  unfold keys_for. set (xs := seq 0 (size k)).
  assert (L : length xs = size k) by apply length_seq.
  assert (H : forall ys, length (flat_map (fun i => map (address i) (filter (test i) xs)) ys)
                         <= length ys * size k).
  { induction ys as [|i ys IH]; [cbn; lia|].
    cbn [flat_map length Nat.mul]. rewrite length_app,length_map.
    pose proof (filter_length_le (test i) xs). lia. }
  specialize (H xs); now rewrite L in H.
Qed.

Lemma pack_limit c L xs (fit : Forall (fun p => p <= L) xs) :
  pack c xs <= divisor c L ^ length xs.
Proof.
  induction fit as [|p ps P fit IH]; [reflexivity|].
  cbn [pack length Nat.pow]. apply Nat.mul_le_mono; [unfold divisor; nia|exact IH].
Qed.

(** The explicit bill includes every model index, the period, either payload,
    and every quotient used by the bounded row formula. *)
Definition bill k := Nat.max (size k) (Nat.max (period k)
  (divisor (period k) (address_limit k) ^ (size k * size k))).
Lemma payload_bound k test : payload k test <= bill k.
Proof.
  unfold payload,bill. eapply Nat.le_trans; [apply pack_limit, addresses_fit|].
  eapply Nat.le_trans; [apply Nat.pow_le_mono_r; [unfold divisor; lia|apply key_count]|].
  eapply Nat.le_trans; [apply Nat.le_max_r|apply Nat.le_max_r].
Qed.
Definition extend_price prev k := Nat.max prev (bill k).
Fixpoint prefix k := match k with 0 => bill 0 | S j => extend_price (prefix j) (S j) end.
Lemma prefix_at i k : i <= k -> bill i <= prefix k.
Proof.
  induction 1.
  - destruct i; [reflexivity | apply Nat.le_max_r].
  - eapply Nat.le_trans; [eassumption|apply Nat.le_max_l].
Qed.
Lemma prefix_least k b : (forall i, i <= k -> bill i <= b) -> prefix k <= b.
Proof.
  induction k; intro all; [apply all; lia|].
  apply Nat.max_lub; [apply IHk; intros; apply all; lia|apply all; lia].
Qed.

Print Assumptions read.
Print Assumptions payload_bound.
Print Assumptions prefix_at.
Print Assumptions prefix_least.
