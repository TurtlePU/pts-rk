(** The supplemental relations for the eight local hierarchy checks. *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.
From Uniform Require Import FiniteTable.
From Uniform Require Validation.
From AppendixA Require FiniteCodes.
From ModelData Require Table.
Import ListNotations.

Definition included b h := Nat.land b h =? b.
Lemma included_spec b h : included b h = true <-> FiniteCodes.subset b h.
Proof.
  unfold included; rewrite Nat.eqb_eq. split.
  - intros E i bit. apply (f_equal (fun x => Nat.testbit x i)) in E.
    rewrite Nat.land_spec in E. unfold FiniteCodes.member in *. rewrite bit in E; exact E.
  - intro sub. apply Nat.bits_inj; intro i. rewrite Nat.land_spec.
    destruct (Nat.testbit b i) eqn:B; cbn; [exact (sub i B)|reflexivity].
Qed.
Definition subsets k := Table.payload k included.
Lemma subset_row k b h (B : b <= Table.top k) (H : h <= Table.top k) :
  Validation.entry (Table.period k) (subsets k) b h <-> FiniteCodes.subset b h.
Proof.
  rewrite <- included_spec. apply Table.read; now apply Table.top_spec.
Qed.

Definition choose k (test : nat -> bool) :=
  match find test (seq 0 (Table.size k)) with Some x => x | None => 0 end.
Lemma choose_fit k test : choose k test <= Table.top k.
Proof.
  unfold choose. destruct (find test _) as [x|] eqn:E; [|lia].
  apply find_some in E as [I _]; apply in_seq in I. apply Table.top_spec; lia.
Qed.
Lemma choose_true k test (some : exists x, x < Table.size k /\ test x = true) :
  test (choose k test) = true.
Proof.
  unfold choose. destruct (find test _) as [x|] eqn:E.
  - exact (proj2 (find_some _ _ E)).
  - destruct some as [x [I yes]].
    pose proof (find_none _ _ E x (proj2 (in_seq (Table.size k) 0 x) ltac:(lia))). congruence.
Qed.

Definition winner_test k a b z :=
  Table.memberb z a && included b (FiniteCodes.hull (S k) z).
Definition counter_test b h u := Table.memberb u b && negb (Table.memberb u h).
Definition winner k a b := choose k (winner_test k a b).
Definition counter k b h := choose k (counter_test b h).

Lemma wins k a b (A : a < Table.size k)
    (edge : FiniteCodes.member b (FiniteCodes.hull (S k) a)) :
  let z := winner k a b in
  FiniteCodes.member z a /\ FiniteCodes.subset b (FiniteCodes.hull (S k) z).
Proof.
  destruct (proj1 (FiniteCodes.hull_law (S k) a b A) edge) as [z [bit sub]].
  assert (some : exists x, x < Table.size k /\ winner_test k a b x = true).
  { exists z. split; [pose proof (FiniteCodes.member_smaller _ _ bit); lia|].
    apply andb_true_iff; split; [exact bit|now apply included_spec]. }
  pose proof (choose_true _ _ some) as ok. apply andb_true_iff in ok as [yes inc].
  split; [exact yes|now apply included_spec].
Qed.

Lemma counters k b h (B : b < Table.size k) (no : ~ FiniteCodes.subset b h) :
  let u := counter k b h in FiniteCodes.member u b /\ ~ FiniteCodes.member u h.
Proof.
  assert (some : exists u, u < Table.size k /\ counter_test b h u = true).
  { destruct (find (counter_test b h) (seq 0 (Table.size k))) as [u|] eqn:E.
    - apply find_some in E as [I yes]; apply in_seq in I. exists u; split; [lia|exact yes].
    - exfalso; apply no. intros u bit. pose proof (FiniteCodes.member_smaller _ _ bit).
      pose proof (find_none _ _ E u (proj2 (in_seq (Table.size k) 0 u) ltac:(lia))) as fail.
      unfold counter_test in fail. change (Table.memberb u b = true) in bit. rewrite bit in fail.
      change (negb (Table.memberb u h) = false) in fail. now apply negb_false_iff in fail. }
  pose proof (choose_true _ _ some) as ok. apply andb_true_iff in ok as [yes neg].
  split; [exact yes|]. apply negb_true_iff in neg. intro hit. change (Table.memberb (counter k b h) h = true) in hit. fold (counter k b h) in neg; congruence.
Qed.

(** The ternary key is address(address(x,y),z). No inverse pairing or
    arithmetic decoding of an unbounded index is required. *)
Lemma address_mono a b c d : a <= c -> b <= d -> address a b <= address c d.
Proof. unfold address; intros; apply Nat.add_le_mono; [apply Nat.mul_le_mono | ]; lia. Qed.

Definition pointer_limit k := address (Table.address_limit k) (Table.top k).
Definition pointer_period k := factorial (pointer_limit k).
Definition pointer_keys k (f : nat -> nat -> nat) :=
  let xs := seq 0 (Table.size k) in
  flat_map (fun x => map (fun y => address (address x y) (f x y)) xs) xs.
Definition pointers k f := pack (pointer_period k) (pointer_keys k f).
Lemma pointer_read k f x y z (X : x <= Table.top k) (Y : y <= Table.top k) (Z : z <= Table.top k)
    (fit : forall a b, f a b <= Table.top k) :
  Validation.entry (pointer_period k) (pointers k f) (address x y) z <-> z = f x y.
Proof.
  unfold Validation.entry,pointers. rewrite (read_pack _ (pointer_limit k)).
  - unfold pointer_keys. rewrite in_flat_map. split.
    + intros [a [_ row]]. apply in_map_iff in row as [b [E _]].
      apply address_inj in E as [ab eqn]; apply address_inj in ab as [-> ->]. symmetry; exact eqn.
    + intros ->. exists x; split.
      * apply in_seq; apply Table.top_spec in X; lia.
      * apply in_map_iff. exists y; split; [reflexivity|]. apply in_seq; apply Table.top_spec in Y; lia.
  - apply factorial_positive.
  - apply address_mono; [apply address_mono | ]; assumption.
  - intros; apply factorial_multiple; assumption.
  - apply Forall_forall. intros p P. apply in_flat_map in P as [a [A P]].
    apply in_map_iff in P as [b [<- B]]. apply in_seq in A,B.
    assert (a <= Table.top k) by (apply Table.top_spec; lia).
    assert (b <= Table.top k) by (apply Table.top_spec; lia).
    specialize (fit a b). apply address_mono; [apply address_mono | ]; assumption.
Qed.

Definition fields k i := match i with
  | 0 => Table.top k | 1 => Table.period k | 2 => Table.membership k
  | 3 => Table.hierarchy k | 4 => subsets k | 5 => pointer_period k
  | 6 => pointers k (winner k) | 7 => pointers k (counter k) | _ => 0 end.

Print Assumptions wins.
Print Assumptions counters.
Print Assumptions pointer_read.
