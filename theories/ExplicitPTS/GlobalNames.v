From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk.PTS Require Import Syntax.
From PTSrk.ExplicitPTS Require Import ClosedTarget Projection PairSchedule PairTest.

Definition names_faithful {n} (f : Fin n -> tree) :=
  (forall i, (exists k, f i = index k) \/ (exists k, f i = symbol k)) /\
  (forall i j, f i = f j -> i = j).

Lemma extend_faithful {n} (f : Fin n -> tree) :
  names_faithful f -> names_faithful (extend_names f).
Proof.
  intros [atoms inj]; split.
  - intros i; dependent elimination i as [fzero | fsucc i]; simpl; [eauto|].
    destruct (atoms i) as [[k ->]|[k ->]]; simpl; eauto.
  - intros i j; dependent elimination i as [fzero | fsucc i];
      dependent elimination j as [fzero | fsucc j]; simpl; auto.
    + destruct (atoms j) as [[k ->]|[k ->]]; simpl; intros E; try discriminate; injection E; lia.
    + destruct (atoms i) as [[k ->]|[k ->]]; simpl; intros E; try discriminate; injection E; lia.
    + destruct (atoms i) as [[k L]|[k L]], (atoms j) as [[l R]|[l R]];
        rewrite L,R; simpl; intros E; try discriminate; f_equal; apply inj;
        rewrite L,R; injection E; intros; f_equal; lia.
Qed.

Lemma atom_shape {n} (f : Fin n -> tree) i : names_faithful f ->
  (forall r, f i <> rank r) /\ (forall o a b, f i <> node o a b).
Proof. intros [K _]; destruct (K i) as [[k ->]|[k ->]]; split; discriminate. Qed.

Lemma projected_injective {n} (t : Term nat n) : forall u f, names_faithful f ->
  project t f = project u f -> t = u.
Proof.
  induction t; destruct u; simpl; intros names F E; try discriminate;
    try solve [injection E as ->; reflexivity].
  all: try solve [eapply False_ind;
    match type of E with
    | ?nm ?i = rank _ => eapply (proj1 (atom_shape nm i F)); exact E
    | rank _ = ?nm ?i => eapply (proj1 (atom_shape nm i F)); symmetry; exact E
    | ?nm ?i = node _ _ _ => eapply (proj2 (atom_shape nm i F)); exact E
    | node _ _ _ = ?nm ?i => eapply (proj2 (atom_shape nm i F)); symmetry; exact E end].
  all: try solve [f_equal; apply (proj2 F); assumption].
  all: injection E as L R; f_equal; [apply (IHt1 _ names F L) |
    first [apply (IHt2 _ _ (extend_faithful _ F) R) | apply (IHt2 _ names F R)]].
Qed.

Lemma raise_scope t : forall h k, closed k t -> closed (S k) (lift 1 h t).
Proof.
  induction t; intros h k0 C; simpl in *; auto.
  - destruct (Nat.ltb_spec0 k h); simpl; lia.
  - destruct C; split; [auto|destruct o; simpl in *; auto].
Qed.

Lemma project_closed {n} (t : Term nat n) : forall f k,
  (forall i, closed k (f i)) -> closed k (project t f).
Proof.
  induction t; intros names k C; simpl; auto.
  all: split; [auto|apply IHt2; intro i; dependent elimination i; simpl;
    [lia | apply raise_scope, C]].
Qed.

Definition globals {n} (i : Fin n) := symbol (number i).
Lemma globals_faithful n : names_faithful (@globals n).
Proof.
  unfold names_faithful, globals; split; [eauto|]; intros i j E; injection E as E; now apply number_injective.
Qed.

(** In the context of earlier statements, use a rigid atom for each
    global name. A closed shared domain is then closed as a literal
    tree, even when it mentions earlier theorems. *)
Theorem compact_pair {n} (b : Term nat (S n)) (T v : Term nat n) :
  accepts (indexed_pair (project b (extend_names globals)) (project T globals)) (project v globals)
    <-> b ◁ v = T.
Proof.
  rewrite indexed_pair_agrees.
  assert (C : closed 0 (project T globals)) by (apply project_closed; intros; exact I).
  rewrite (proj1 (one_test_per_pair _ _ C)), <- substitution_agreement.
  split; [apply projected_injective, globals_faithful | intros ->; reflexivity].
Qed.
