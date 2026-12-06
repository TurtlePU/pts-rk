(** Equality transport for the exact full-NAT formulas.  This follows from
    ordinary first-order model congruence and does not use recurrence laws. *)
From Stdlib Require Import Lists.List.
From Hw Require Import HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidScopedSemantics HFullNatGraphs.
From Hw Require Export HSetoidRewrite.
Import ListNotations.
Unset Implicit Arguments.

Theorem hs_slots_proper M (HM : hs_model M) xs ys :
  Forall2 (hs_equality M) xs ys ->
  forall n, hs_equality M (hs_slots M xs n) (hs_slots M ys n).
Proof.
  intro H. induction H; intros [|n]; cbn [hs_slots nth].
  - apply hs_model_reflexive, HM.
  - apply hs_model_reflexive, HM.
  - exact H.
  - apply IHForall2.
Qed.

Theorem hs_template_denote_proper M (classic : h_classical) (HM : hs_model M) p xs ys :
  Forall2 (hs_equality M) xs ys ->
  (hs_template_denote M xs p <-> hs_template_denote M ys p).
Proof.
  intro H. apply (hs_formula_denote_proper M classic HM).
  exact (hs_slots_proper M HM xs ys H).
Qed.

Theorem hfg_add_proper M (classic : h_classical) (HM : hs_model M) a a' b b' c c' :
  hs_equality M a a' -> hs_equality M b b' -> hs_equality M c c' ->
  (hfg_add M a b c <-> hfg_add M a' b' c').
Proof.
  intros Ea Eb Ec. unfold hfg_add. apply (hs_template_denote_proper M classic HM).
  repeat constructor; assumption.
Qed.
Theorem hfg_mul_proper M (classic : h_classical) (HM : hs_model M) a a' b b' c c' :
  hs_equality M a a' -> hs_equality M b b' -> hs_equality M c c' ->
  (hfg_mul M a b c <-> hfg_mul M a' b' c').
Proof.
  intros Ea Eb Ec. unfold hfg_mul. apply (hs_template_denote_proper M classic HM).
  repeat constructor; assumption.
Qed.
Theorem hfg_exp_proper M (classic : h_classical) (HM : hs_model M) a a' b b' :
  hs_equality M a a' -> hs_equality M b b' ->
  (hfg_exp M a b <-> hfg_exp M a' b').
Proof.
  intros Ea Eb. unfold hfg_exp. apply (hs_template_denote_proper M classic HM).
  repeat constructor; assumption.
Qed.
Theorem hfg_one_proper M (classic : h_classical) (HM : hs_model M) a b :
  hs_equality M a b -> (hfg_one M a <-> hfg_one M b).
Proof.
  intro E. unfold hfg_one. apply (hs_template_denote_proper M classic HM).
  repeat constructor; assumption.
Qed.

(** These morphisms remain opt-in: [hfg_setoid] supplies them only to the
    current proof, with its explicit model and classical-logic arguments. *)
Theorem hfg_add_morphism M (classic : h_classical) (HM : hs_model M) :
  Proper (hs_equality M ==> hs_equality M ==> hs_equality M ==> iff) (hfg_add M).
Proof. intros a a' Ea b b' Eb c c' Ec. now apply hfg_add_proper. Qed.
Theorem hfg_mul_morphism M (classic : h_classical) (HM : hs_model M) :
  Proper (hs_equality M ==> hs_equality M ==> hs_equality M ==> iff) (hfg_mul M).
Proof. intros a a' Ea b b' Eb c c' Ec. now apply hfg_mul_proper. Qed.
Theorem hfg_exp_morphism M (classic : h_classical) (HM : hs_model M) :
  Proper (hs_equality M ==> hs_equality M ==> iff) (hfg_exp M).
Proof. intros a a' Ea b b' Eb. now apply hfg_exp_proper. Qed.
Theorem hfg_one_morphism M (classic : h_classical) (HM : hs_model M) :
  Proper (hs_equality M ==> iff) (hfg_one M).
Proof. exact (hfg_one_proper M classic HM). Qed.

Ltac hfg_setoid M classic HM :=
  hs_setoid M classic HM;
  let A := fresh "Hhfg_add" in pose proof (hfg_add_morphism M classic HM) as A;
  let P := fresh "Hhfg_mul" in pose proof (hfg_mul_morphism M classic HM) as P;
  let E := fresh "Hhfg_exp" in pose proof (hfg_exp_morphism M classic HM) as E;
  let O := fresh "Hhfg_one" in pose proof (hfg_one_morphism M classic HM) as O.

Print Assumptions hfg_add_proper.
Print Assumptions hfg_mul_proper.
Print Assumptions hfg_exp_proper.
Print Assumptions hfg_add_morphism.
Print Assumptions hfg_mul_morphism.
Print Assumptions hfg_exp_morphism.
Print Assumptions hfg_one_morphism.
