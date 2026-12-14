From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals PairSchedule.
Import ListNotations.

(** Use the first index carrying a value as its canonical word-sized
    name. A sorted grouping can assign different names with exactly the
    same equality relation. This construction specifies and implements the
    table without requiring hashing or axioms about collisions. *)
Section Naming.
Context {A : Type} (eqd : forall x y : A, {x=y}+{x<>y}).
Fixpoint name (x : A) (dictionary : list A) :=
  match dictionary with [] => 0
  | y::ys => if eqd x y then 0 else S (name x ys) end.

Lemma name_present x xs : In x xs -> nth_error xs (name x xs) = Some x.
Proof.
  induction xs as [|y ys IH]; simpl; [tauto|].
  destruct (eqd x y) as [->|N]; auto; simpl; intros [E|H]; [congruence|auto].
Qed.
Lemma name_exact x y xs : In x xs -> In y xs -> (name x xs = name y xs <-> x=y).
Proof.
  intros X Y; pose proof (name_present _ _ X); pose proof (name_present _ _ Y);
    intuition congruence.
Qed.
Lemma name_bounded x xs : name x xs <= length xs.
Proof. induction xs; simpl; [lia | destruct (eqd x a); lia]. Qed.
End Naming.

Definition slice {A} (text : list A) i len := firstn len (skipn i text).
Definition key_eq := list_eq_dec token_eq.
Definition table (text : list token) h :=
  let keys := map (fun i => slice text i (2^h)) (seq 0 (length text)) in
  map (fun k => name key_eq k keys) keys.

Lemma read_table text h i : i < length text ->
  nth_error (table text h) i =
  Some (name key_eq (slice text i (2^h))
    (map (fun j => slice text j (2^h)) (seq 0 (length text)))).
Proof.
  intro H; unfold table; rewrite !nth_error_map, nth_error_seq; apply Nat.ltb_lt in H; rewrite H; reflexivity.
Qed.

Lemma block_names_exact text h i j : i < length text -> j < length text ->
  (nth_error (table text h) i = nth_error (table text h) j <->
   slice text i (2^h) = slice text j (2^h)).
Proof.
  intros I J; rewrite !read_table by assumption.
  split; [intros E; injection E as E; eapply (proj1 (name_exact _ _ _ _ _ _)); exact E |
          intros ->; reflexivity].
  Unshelve. all: apply in_map_iff; eexists; split; [reflexivity | apply in_seq; lia].
Qed.

Lemma slice_split {A} (text : list A) i l r :
  slice text i (l+r) = slice text i l ++ slice text (i+l) r.
Proof.
  unfold slice; rewrite split_span, skipn_skipn; replace (l+i) with (i+l) by lia; reflexivity.
Qed.

Lemma short_prefix {A} (text : list A) i l r : l <= r ->
  slice text i l = firstn l (slice text i r).
Proof. intros H; unfold slice; rewrite firstn_firstn, Nat.min_l by lia; reflexivity. Qed.

(** Four name reads: the first and last power-of-two block of each
    interval. Names are shared across the concatenated arrays; each
    queried interval is confined to its own array by its caller. *)
Definition two_blocks text i j len :=
  let h := Nat.log2 len in
  let slack := len - 2^h in
  let names := table text h in
  nth_error names i = nth_error names j /\
  nth_error names (i+slack) = nth_error names (j+slack).

Theorem two_blocks_exact text i j len : 0 < len ->
  i+len <= length text -> j+len <= length text ->
  (two_blocks text i j len <-> slice text i len = slice text j len).
Proof.
  intros P I J; unfold two_blocks; set (k := 2^Nat.log2 len).
  pose proof (Nat.log2_spec len ltac:(lia)) as L; fold k in L.
  assert (K : 0 < k) by (unfold k; pose proof (Nat.pow_nonzero 2 (Nat.log2 len) ltac:(lia)); lia).
  assert (D : len-k <= k) by (change (k <= len < 2*k) in L; lia).
  assert (E : len = (len-k)+k) by lia.
  rewrite !block_names_exact by lia; fold k.
  split.
  - intros [F B]; rewrite E at 1 2; rewrite !slice_split; f_equal; auto.
    rewrite !(short_prefix _ _ _ k D); now rewrite F.
  - intros H; split.
    + rewrite (short_prefix text i k len (proj1 L)), (short_prefix text j k len (proj1 L)); now rewrite H.
    + rewrite E in H at 1 2; rewrite !slice_split in H.
      apply split_equal in H as [_ H]; auto.
      unfold slice; rewrite !length_firstn, !length_skipn, !Nat.min_l; lia.
Qed.
