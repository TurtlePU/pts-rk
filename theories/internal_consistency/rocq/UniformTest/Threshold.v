(** The guarded numeral test for the structural interpretation. Every
    occurrence of a domain or atom is selected inside functional R. *)
From Stdlib Require Import List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Fragments Require LevelBoundary.
From AppendixA Require FiniteModel.
From Robinson Require ModelDiagram.
From UniformLogic Require Branch.
From UniformTest Require Admission Diagram.
Import ListNotations FirstOrder FunctionalSyntax.

Definition test s l r n := Diagram.sentence s l r (Admission.admitted n).
Local Definition side k n := Branch.translate (Diagram.finite k) (@Diagram.origin 0) (Admission.admitted n).

Lemma at_or_below k n : n <= k -> derives [] (side k n).
Proof.
  intro h; unfold side; rewrite Diagram.at_level.
  apply (proj1 (ModelDiagram.fixed_level_diagram _ _ _)).
  now apply (proj2 (LevelBoundary.numeral_exact _ _ _)).
Qed.

Lemma above k n : k < n -> derives [] (neg (side k n)).
Proof.
  intro h; unfold side; rewrite Diagram.at_level.
  apply (proj2 (ModelDiagram.fixed_level_diagram _ _ _)).
  intro sat; apply (proj1 (LevelBoundary.numeral_exact _ _ _)) in sat; lia.
Qed.

Theorem both_admit s i j n : n <= i -> n <= j ->
  derives [] (test s (Diagram.finite i) (Diagram.finite j) n).
Proof.
  intros a b; apply Branch.merge; apply Branch.under; now apply at_or_below.
Qed.

(** Even a completely different right interpretation cannot rescue an
    undersized left model while its selector holds. *)
Theorem finite_left_forces_guard s i r n : i < n ->
  derives [] (implication (test s (Diagram.finite i) r n) (neg s)).
Proof.
  intro h; apply implication_intro, implication_intro.
  eapply implication_elim; [apply Branch.under, Branch.under, above; exact h|].
  apply (proj1 (Branch.on_left s (Diagram.finite i) r (Admission.admitted n) 0 Diagram.origin));
    [now left|apply hypothesis; right; now left].
Qed.

Theorem adjacent s k :
  derives [] (iff (test s (Diagram.finite k) (Diagram.finite (S k)) (S k)) (neg s)).
Proof.
  apply conjunction_intro; [apply finite_left_forces_guard; lia|].
  apply implication_intro.
  apply (proj2 (Branch.on_right s (Diagram.finite k) (Diagram.finite (S k)) (Admission.admitted (S k)) 0 Diagram.origin));
    [now left|apply Branch.under, at_or_below; lia].
Qed.

Theorem beyond_both s i j n : i < n -> j < n ->
  derives [] (neg (test s (Diagram.finite i) (Diagram.finite j) n)).
Proof.
  intros a b. apply implication_intro, (Branch.cases _ s).
  - eapply implication_elim; [apply Branch.under, Branch.under, above; exact a|].
    apply (proj1 (Branch.on_left s (Diagram.finite i) (Diagram.finite j) (Admission.admitted n) 0 Diagram.origin));
      [now left|apply hypothesis; right; now left].
  - eapply implication_elim; [apply Branch.under, Branch.under, above; exact b|].
    apply (proj1 (Branch.on_right s (Diagram.finite i) (Diagram.finite j) (Admission.admitted n) 0 Diagram.origin));
      [now left|apply hypothesis; right; now left].
Qed.
Print Assumptions finite_left_forces_guard.
Print Assumptions adjacent.
Print Assumptions beyond_both.
