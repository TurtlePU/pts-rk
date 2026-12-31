From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk.PTS Require Import Syntax.
From PTSrk.ExplicitPTS Require Import ClosedTarget Paths.

Definition extend_names {n} (names : Fin n -> tree) : Fin (S n) -> tree :=
  fin_match (index 0) (fun i => lift 1 0 (names i)).

Fixpoint project {n} (t : Term nat n) : (Fin n -> tree) -> tree :=
  match t with
  | 𝓤 r => fun _ => rank r
  | var i => fun names => names i
  | Π a b => fun names => node prod_tag (project a names) (project b (extend_names names))
  | lam a b => fun names => node lam_tag (project a names) (project b (extend_names names))
  | app a b => fun names => node app_tag (project a names) (project b names)
  end.

Lemma project_ext {n} (t : Term nat n) : forall f g,
  (forall i, f i = g i) -> project t f = project t g.
Proof.
  induction t; simpl; intros f0 g H; auto; f_equal; auto;
    apply IHt2; intro i; dependent elimination i; simpl; congruence.
Qed.

Lemma project_rename {m} (t : Term nat m) : forall n (f : Fin m -> Fin n) names,
  project (rename f t) names = project t (fun i => names (f i)).
Proof.
  induction t; simpl; intros; rewrite ?IHt1, ?IHt2; f_equal;
    try apply project_ext; intros i; dependent elimination i; reflexivity.
Qed.

Local Ltac split_indices :=
  repeat match goal with
  | |- context[?a <? ?b] => destruct (Nat.ltb_spec0 a b)
  | |- context[?a ?= ?b] => destruct (Nat.compare_spec a b)
  end.

Lemma lift_commute t : forall j h m, m <= h ->
  lift j (S h) (lift 1 m t) = lift 1 m (lift j h t).
Proof.
  induction t; intros j h m H; simpl; auto.
  - split_indices; simpl; f_equal; lia.
  - f_equal; [auto | destruct o; simpl; apply IHt2; lia].
Qed.

Lemma project_lift {n} (t : Term nat n) : forall names j h,
  lift j h (project t names) = project t (fun i => lift j h (names i)).
Proof.
  induction t; intros names j h; simpl; rewrite ?IHt1, ?IHt2; try reflexivity;
    f_equal; apply project_ext; intro i; dependent elimination i; simpl.
  all: try (destruct h; reflexivity); apply lift_commute; lia.
Qed.

Lemma project_shift {n} (t : Term nat n) names :
  project (shift t) (extend_names names) = lift 1 0 (project t names).
Proof. unfold shift; rewrite project_rename, project_lift; reflexivity. Qed.

Lemma project_replace {m} (t : Term nat m) : forall n (f : Fin m -> Term nat n) names,
  project (replace f t) names = project t (fun i => project (f i) names).
Proof.
  induction t; intros; simpl; rewrite ?IHt1, ?IHt2; try reflexivity;
    f_equal; apply project_ext; intro i; dependent elimination i; simpl; auto using project_shift.
Qed.

Lemma lift_insert t : forall k m h, m <= k ->
  lift 1 (m+h) (lift k h t) = lift (S k) h t.
Proof.
  induction t; intros k0 m h H; simpl; auto.
  - split_indices; simpl; f_equal; lia.
  - f_equal; [auto | destruct o; simpl; replace (S (m+h)) with (m+S h) by lia; auto].
Qed.

Lemma substitute_weaken t : forall k m v, m <= k ->
  substitute (S k) v (lift 1 m t) = lift 1 m (substitute k v t).
Proof.
  induction t; intros k0 m v H; simpl; auto.
  - split_indices; simpl; split_indices; try (f_equal; lia).
    all: subst; symmetry; rewrite <- (Nat.add_0_r m) at 1; apply lift_insert; lia.
  - f_equal; [auto | destruct o; simpl; apply IHt2; lia].
Qed.

Lemma project_substitute {n} (t : Term nat n) : forall names k v,
  substitute k v (project t names) = project t (fun i => substitute k v (names i)).
Proof.
  induction t; intros; simpl; rewrite ?IHt1, ?IHt2; try reflexivity;
    f_equal; apply project_ext; intro i; dependent elimination i; simpl; auto;
    apply substitute_weaken; lia.
Qed.

Lemma cancel_weaken t : forall k v, substitute k v (lift 1 k t) = t.
Proof.
  induction t; intros; simpl; auto.
  - split_indices; simpl; f_equal; lia.
  - f_equal; auto.
Qed.

Lemma lift_zero t : forall h, lift 0 h t = t.
Proof.
  induction t; intros; simpl; auto.
  - split_indices; f_equal; lia.
  - f_equal; auto.
Qed.

Theorem substitution_agreement {n} (b : Term nat (S n)) (v : Term nat n) names :
  project (b ◁ v) names =
  substitute 0 (project v names) (project b (extend_names names)).
Proof.
  unfold subst; rewrite project_replace, project_substitute; apply project_ext.
  intro i; dependent elimination i; simpl; [|symmetry; apply cancel_weaken].
  symmetry; apply lift_zero.
Qed.

Fixpoint number {n} (i : Fin n) :=
  match i with fzero => 0 | fsucc j => S (number j) end.
Lemma number_injective {n} (i j : Fin n) : number i = number j -> i = j.
Proof.
  revert j; induction i; intros j; dependent elimination j; simpl; try congruence.
  intros H; f_equal; apply IHi; lia.
Qed.

Fixpoint prefix_tree {n} (t : Term nat n) :=
  match t with
  | 𝓤 r => rank r
  | var i => index (number i)
  | Π a b => node prod_tag (prefix_tree a) (prefix_tree b)
  | lam a b => node lam_tag (prefix_tree a) (prefix_tree b)
  | app a b => node app_tag (prefix_tree a) (prefix_tree b)
  end.

Lemma prefix_project {n} (t : Term nat n) :
  prefix_tree t = project t (fun i => index (number i)).
Proof.
  induction t; simpl; rewrite ?IHt1, ?IHt2; try reflexivity;
    f_equal; apply project_ext; intro i; dependent elimination i; simpl;
    f_equal; lia.
Qed.

Lemma prefix_injective {n} (t u : Term nat n) : prefix_tree t = prefix_tree u -> t = u.
Proof.
  revert u; induction t; destruct u; simpl; try discriminate;
    intros E; injection E; intros; f_equal; auto using number_injective.
Qed.

Definition term_equal {n} (a b : Term nat n) : {a=b}+{a<>b}.
Proof.
  destruct (tree_eq (prefix_tree a) (prefix_tree b)) as [E|N].
  - left; now apply prefix_injective.
  - right; intros ->; contradiction.
Defined.

Lemma prefix_size {n} (t : Term nat n) : size (prefix_tree t) = tokens t.
Proof. induction t; simpl; congruence. Qed.

Lemma extend_indices n (i : Fin (S n)) :
  extend_names (fun j => index (number j)) i = index (number i).
Proof. dependent elimination i; simpl; f_equal; lia. Qed.

Theorem prefix_substitution {n} (b : Term nat (S n)) (v : Term nat n) :
  prefix_tree (b ◁ v) = substitute 0 (prefix_tree v) (prefix_tree b).
Proof.
  rewrite !prefix_project, substitution_agreement; f_equal; apply project_ext, extend_indices.
Qed.

Lemma prefix_shift {n} (t : Term nat n) :
  prefix_tree (shift t) = lift 1 0 (prefix_tree t).
Proof.
  rewrite !prefix_project, <- project_shift; apply project_ext; intro i; symmetry; apply extend_indices.
Qed.
