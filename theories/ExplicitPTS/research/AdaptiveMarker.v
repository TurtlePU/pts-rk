From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget.

(** The extra token is a rigid symbol outside the embedded ordinary syntax. *)
Definition marker := symbol 0.

Fixpoint embed (t : tree) : tree :=
  match t with
  | symbol i => symbol (S i)
  | node o l r => node o (embed l) (embed r)
  | _ => t
  end.

Fixpoint fill (v t : tree) : tree :=
  match t with
  | symbol 0 => v
  | symbol (S i) => symbol i
  | node o l r => node o (fill v l) (fill v r)
  | _ => t
  end.

Lemma fill_embed v t : fill v (embed t) = t.
Proof. induction t; cbn; congruence. Qed.

Lemma size_embed t : size (embed t) = size t.
Proof. induction t; cbn; congruence. Qed.

Definition wrap (v t : tree) : tree :=
  if tree_eq t (embed v) then marker else t.

Fixpoint normalize (v t : tree) : tree :=
  match t with
  | node o l r => wrap v (node o (normalize v l) (normalize v r))
  | _ => wrap v t
  end.

Lemma wrap_smaller v t : size t < size v -> wrap v t = t.
Proof.
  unfold wrap; destruct (tree_eq t (embed v)) as [->|N]; auto.
  rewrite size_embed; lia.
Qed.

Lemma normalize_smaller v t : size t < size v -> normalize v t = t.
Proof.
  induction t; intro L; cbn [normalize]; try now apply wrap_smaller.
  cbn [size] in L.
  rewrite IHt1, IHt2 by lia; apply wrap_smaller; exact L.
Qed.

Lemma wrap_embedded v : wrap v (embed v) = marker.
Proof. unfold wrap; destruct (tree_eq (embed v) (embed v)); congruence. Qed.

Lemma normalize_embedded_value v : normalize v (embed v) = marker.
Proof.
  destruct v; cbn [normalize embed].
  - exact (wrap_embedded (rank r)).
  - exact (wrap_embedded (symbol i)).
  - exact (wrap_embedded (index k)).
  - rewrite !normalize_smaller by (rewrite size_embed; cbn [size]; lia).
    exact (wrap_embedded (node o v1 v2)).
Qed.

Lemma fill_wrap v t : fill v (wrap v t) = fill v t.
Proof.
  unfold wrap; destruct (tree_eq t (embed v)) as [->|N]; auto.
  now rewrite fill_embed.
Qed.

Lemma fill_normalize v t : fill v (normalize v t) = fill v t.
Proof. induction t; cbn [normalize]; rewrite fill_wrap; cbn [fill]; congruence. Qed.

Lemma normalize_filled v t : normalize v (embed (fill v t)) = normalize v t.
Proof.
  induction t; try reflexivity.
  - destruct i; [|reflexivity]. rewrite normalize_embedded_value.
    cbn [normalize]; unfold wrap; destruct (tree_eq _ _); reflexivity.
  - cbn [fill embed normalize]; now rewrite IHt1, IHt2.
Qed.

Theorem marker_equality v s t :
  normalize v s = normalize v t <-> fill v s = fill v t.
Proof.
  split.
  - intro E; apply (f_equal (fill v)) in E; now rewrite !fill_normalize in E.
  - intro E; rewrite <- (normalize_filled v s), <- (normalize_filled v t), E; reflexivity.
Qed.

(** Replace the distinguished index by the marker at its binder depth.
    The original substitution decrements indices above it. *)
Fixpoint mark (k : nat) (b : tree) : tree :=
  match b with
  | index i => match Nat.compare i k with
               | Lt => index i | Eq => marker | Gt => index (pred i) end
  | node o l r => node o (mark k l) (mark (under o k) r)
  | _ => embed b
  end.

Lemma fill_mark b : forall k v, closed 0 v ->
  fill v (mark k b) = substitute k v b.
Proof.
  induction b; intros j v C; cbn [mark fill substitute embed]; try reflexivity.
  - destruct (Nat.compare k j); cbn [fill marker]; auto using eq_sym, lift_closed.
  - now rewrite IHb1, IHb2 by assumption.
Qed.

Theorem closed_argument_views b T v k : closed 0 v ->
  (normalize v (mark k b) = normalize v (embed T) <-> substitute k v b = T).
Proof. intro C; rewrite marker_equality, fill_embed, fill_mark by assumption; reflexivity. Qed.

Definition compare_tree (s t : tree) : bool :=
  if tree_eq s t then true else false.
Lemma compare_tree_exact s t : compare_tree s t = true <-> s=t.
Proof. unfold compare_tree; destruct (tree_eq s t); intuition congruence. Qed.

Definition compare_argument (b T v : tree) : bool :=
  match first 0 b with
  | None => compare_tree (substitute 0 (rank 0) b) T
  | Some _ => if closed_dec 0 v
              then compare_tree (normalize v (mark 0 b)) (normalize v (embed T))
              else false
  end.

Theorem compare_argument_exact b T v : closed 0 T ->
  (compare_argument b T v = true <-> substitute 0 v b = T).
Proof.
  intro CT; unfold compare_argument; destruct (first 0 b) as [p|] eqn:F.
  - destruct (closed_dec 0 v) as [C|O].
    + rewrite compare_tree_exact; now apply closed_argument_views.
    + split; [discriminate|intro E].
      destruct (first_occurrence b T p F CT v E) as [C _]; contradiction.
  - rewrite compare_tree_exact, (absent_independent b 0 v (rank 0) F).
    reflexivity.
Qed.

Print Assumptions marker_equality.
Print Assumptions closed_argument_views.
Print Assumptions compare_argument_exact.
