(** A canonical finite hypothesis for a diagram. Its index is fixed without
    giving a proof or a target formula. Each stage admits another possible
    H axiom and permits one more bounded generalization of the old guard. *)
From Stdlib Require Import Arith.PeanoNat PArith.PArith Logic.ConstructiveEpsilon Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories.
From Robinson Require Import FiniteFold.

From Fragments Require CodedFragments.
From RankPrefix Require Bounded.
From FiniteReflection Require Reading Inference.
Import FirstOrder FunctionalSyntax.

Definition default_atom := Reading.H.Eq (Reading.H.Var 0) (Reading.H.Var 0).
Definition atom_at i :=
  match CodedFragments.tag_at (Pos.of_nat (S i)) with
  | Some tag =>
      match Theories.axiom_formula Theories.TH tag with
      | Some a => a
      | None => default_atom
      end
  | None => default_atom
  end.

Fixpoint axioms n :=
  match n with
  | 0 => Reading.leaf default_atom
  | S i => Reading.fork (axioms i) (Reading.leaf (atom_at i))
  end.

Fixpoint under_binders axioms depth :=
  match depth with
  | 0 => axioms
  | S d => Reading.fork axioms (Reading.bind (under_binders axioms d))
  end.

Definition stage b := under_binders (axioms b) b.

Lemma default_genuine : Inference.genuine (Reading.leaf default_atom).
Proof. exists (Theories.LEqRefl (Reading.H.Var 0)); reflexivity. Qed.

Lemma atom_genuine i : Inference.genuine (Reading.leaf (atom_at i)).
Proof.
  unfold atom_at. destruct (CodedFragments.tag_at _) as [tag|]; [|apply default_genuine].
  destruct (Theories.axiom_formula _ tag) as [a|] eqn:E; [now exists tag|apply default_genuine].
Qed.

Theorem genuine b : Inference.genuine (stage b).
Proof.
  assert (valid : Inference.genuine (axioms b)).
  { induction b; [apply default_genuine|split; auto using atom_genuine]. }
  unfold stage; generalize b at 2; intro depth; induction depth; simpl; tauto.
Qed.

Lemma occurs a : Inference.genuine (Reading.leaf a) -> exists i, atom_at i = a.
Proof.
  intros [tag ok]. pose (c := CodedFragments.code_of_tag tag).
  exists (Nat.pred (Pos.to_nat c)). unfold atom_at.
  replace (S (Nat.pred (Pos.to_nat c))) with (Pos.to_nat c) by
    (pose proof (Pos2Nat.is_pos c); lia).
  rewrite Pos2Nat.id, (proj2 (CodedFragments.tag_at_exact c tag) eq_refl), ok.
  reflexivity.
Qed.

Definition entails g h := forall n G (top period data env : term n),
  derives G (Reading.test top period data env g) ->
  derives G (Reading.test top period data env h).

Lemma generalize g h : entails g h -> entails (Reading.bind g) (Reading.bind h).
Proof.
  intros supply n G top c b e all. apply universal_intro, implication_intro, supply.
  pose proof (under _ _ (less_equal (variable fzero) (Reading.raise top))
                (Bounded.fresh_body G _ all)) as fresh.
  exact (implication_elim _ _ _ _ fresh (here_rule _ _)).
Qed.

Lemma base catalogue d : entails (under_binders catalogue d) catalogue.
Proof. destruct d; intros n G top c b e test; [exact test|exact (conjunction_left _ _ _ _ test)]. Qed.

Lemma lift_catalogue g h d : entails g h -> entails (under_binders g d) (under_binders h d).
Proof.
  intro supply; induction d; [exact supply|].
  intros n G top c b e test; apply conjunction_intro.
  - apply supply; exact (conjunction_left _ _ _ _ test).
  - apply (generalize _ _ IHd); exact (conjunction_right _ _ _ _ test).
Qed.

Lemma shorter catalogue d : entails (under_binders catalogue (S d)) (under_binders catalogue d).
Proof.
  induction d; [apply base|]. intros n G top c b e test; apply conjunction_intro.
  - exact (conjunction_left _ _ _ _ test).
  - apply (generalize _ _ IHd); exact (conjunction_right _ _ _ _ test).
Qed.

Lemma old_axioms i : entails (axioms (S i)) (axioms i).
Proof. intros n G top c b e test; exact (conjunction_left _ _ _ _ test). Qed.

Lemma previous i : entails (stage (S i)) (stage i).
Proof.
  intros n G top c b e test.
  apply (lift_catalogue _ _ i (old_axioms i)); apply shorter; exact test.
Qed.

Lemma weaken_index i j : i <= j -> entails (stage j) (stage i).
Proof.
  intros le; induction le; intros n G top c b e test; [exact test|].
  apply IHle; apply previous; exact test.
Qed.

Definition covers g : Inference.genuine g -> {b : nat & entails (stage b) g}.
Proof.
  induction g as [a|g left h right|g body]; intro ok.
  - destruct (constructive_indefinite_ground_description_nat
      (fun i => atom_at i = a) (fun i => Reading.H.formula_eq_dec (atom_at i) a)
      (occurs a ok)) as [i at_i].
    exists (S i); intros n G top c b e test; rewrite <- at_i.
    exact (conjunction_right _ _ _ _ (base _ _ _ _ _ _ _ _ test)).
  - destruct (left (proj1 ok)) as [i first], (right (proj2 ok)) as [j second].
    exists (Nat.max i j); intros n G top c b e test; apply conjunction_intro.
    + apply first; apply (weaken_index _ _ (Nat.le_max_l i j)); exact test.
    + apply second; apply (weaken_index _ _ (Nat.le_max_r i j)); exact test.
  - destruct (body ok) as [i inner]. exists (S i); intros n G top c b e test.
    apply (generalize _ _ inner).
    apply (generalize _ _ (lift_catalogue _ _ i (old_axioms i))).
    exact (conjunction_right _ _ _ _ test).
Defined.

Print Assumptions genuine.
Print Assumptions covers.
