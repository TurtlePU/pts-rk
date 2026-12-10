From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith micromega.Lia.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms MM0SyntaxSoundness
  MM0ComputationalAdequacy.
From PTSrk.MM0Compiler.Binary Require Import Raw Conversion Instances.
From PTSrk.MM0Compiler.Binary Require RawRules Emit.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms MM0SyntaxSoundness.
Local Open Scope bool_scope.

Definition canonical e := closed (Emit.raw_expr e) = true /\ normal (Emit.raw_expr e) (Emit.raw_expr e).

Lemma sorted_canonical e s : SortedExpr [] e s -> canonical e.
Proof.
  remember (@nil Sort) as env. intros H; induction H; subst; try solve [destruct i; discriminate].
  all: repeat match goal with H : [] = [] -> _ |- _ => specialize (H eq_refl) end.
  all: unfold canonical in *; repeat match goal with H : _ /\ _ |- _ => destruct H end;
    split; cbn [Emit.raw_expr closed forallb]; try solve [repeat rewrite Bool.andb_true_iff; auto].
  all: apply builtin; [reflexivity|repeat constructor; assumption].
Qed.

Definition environment args i := Emit.raw_expr (MM0ComputationalAdequacy.arguments args i).

Lemma env_canonical args sorts : arguments_sorted [] args sorts = true ->
  forall i, canonical (MM0ComputationalAdequacy.arguments args i).
Proof.
  intro H; apply arguments_sorted_exact in H. unfold MM0ComputationalAdequacy.arguments.
  induction H as [|x s xs sorts X Xs IH]; intros [|i]; cbn [nth].
  - apply (sorted_canonical _ _ (sorted_zero [])).
  - apply (sorted_canonical _ _ (sorted_zero [])).
  - exact (sorted_canonical _ _ X).
  - apply IH.
Qed.

Lemma scoped_instance args : forall t, scoped (length args) t = true ->
  instantiate (map Emit.raw_expr args) t = replace (environment args) t.
Proof.
  fix IH 1. destruct t as [i|id xs]; cbn [instantiate replace scoped].
  - intros H%Nat.ltb_lt. unfold environment, MM0ComputationalAdequacy.arguments.
    rewrite (@nth_indep term _ i (param i) (Emit.raw_expr EZ)) by (rewrite length_map; exact H).
    now rewrite map_nth.
  - intro H; f_equal. induction xs; [reflexivity|].
    apply Bool.andb_true_iff in H as [Hx Hs]. cbn [map]. f_equal; auto.
Qed.

Lemma replace_expr rho e : replace (fun i => Emit.raw_expr (rho i)) (Emit.raw_expr e) =
  Emit.raw_expr (substitute rho e).
Proof. induction e; cbn [replace Emit.raw_expr substitute map]; congruence. Qed.

Lemma replace_atom rho a : replace (fun i => Emit.raw_expr (rho i)) (Emit.raw_atom a) =
  Emit.raw_atom (substitute_atom rho a).
Proof.
  destruct a as [p xs]; cbn [Emit.raw_atom replace substitute_atom fst snd]; f_equal.
  rewrite !map_map. apply map_ext; apply replace_expr.
Qed.

Definition clause n t a := scoped n t && recognizes 64 t (Emit.raw_atom a).
Definition describes name r :=
  let logical := axiom_rule name in
  parameters r = length (variables logical) /\
  clause (parameters r) (result r) (conclusion logical) = true /\
  Forall2 (fun t a => clause (parameters r) t a = true) (assumptions r) (premises logical).

Lemma all_described : Forall2 describes all_axioms RawRules.rules.
Proof. repeat constructor. Qed.

Lemma entry i name : nth_error all_axioms i = Some name ->
  exists r, nth_error RawRules.rules i = Some r /\ describes name r.
Proof.
  assert (lookup : forall ns rs, Forall2 describes ns rs -> forall j n, nth_error ns j = Some n ->
    exists r, nth_error rs j = Some r /\ describes n r).
  { intros ns rs H; induction H as [|n r ns rs Nr More IH]; intros [|j] v E; cbn in *;
    try discriminate; [inversion E; subst; exists r; auto | exact (IH _ _ E)]. }
  apply (lookup _ _ all_described).
Qed.

Lemma field args sorts t a : arguments_sorted [] args sorts = true ->
  clause (length args) t a = true ->
  let actual := instantiate (map Emit.raw_expr args) t in
  closed actual = true /\ normal actual (Emit.raw_atom (substitute_atom (MM0ComputationalAdequacy.arguments args) a)).
Proof.
  intros sorted [S R]%Bool.andb_true_iff. rewrite scoped_instance by exact S.
  pose proof (env_canonical _ _ sorted) as H. split.
  - apply replacing_closed; intros i; apply (proj1 (H i)).
  - rewrite <- replace_atom. apply instantiate_normal with (k:=64); auto;
      intros i; apply (proj1 (H i)) || apply (proj2 (H i)).
Qed.

Print Assumptions entry.
Print Assumptions field.
