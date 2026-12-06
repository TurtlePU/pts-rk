(** Small valuation and bounded-quantifier interfaces for native EA coding.
    These preserve the literal object-language bounded quantifiers. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers
  EANativeInduction.
Unset Implicit Arguments.

Definition enc_values M (xs : list (er_carrier M)) : er_valuation M :=
  fun i => nth i xs (er_default M).

Lemma enc_values_cons M x xs i :
  enc_values M (x :: xs) i = er_extend M x (enc_values M xs) i.
Proof. destruct i; reflexivity. Qed.

Lemma enc_term_lift M rho t x v :
  er_term_denote M (er_extend M x rho) (ren_term S t) v <->
  er_term_denote M rho t v.
Proof. exact (er_term_denote_ren M (er_extend M x rho) S t v). Qed.

Lemma enc_bounded_exists_denote M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) rho t p b : er_term_denote M rho t b ->
  (er_formula_denote M rho (bounded_exists t p) <->
    exists x, er_order M x b /\ er_formula_denote M (er_extend M x rho) p).
Proof.
  intro Hb. change (er_formula_denote M rho
    (ean_exists_bounded (ren_term S t) p) <->
    exists x, er_order M x b /\ er_formula_denote M (er_extend M x rho) p).
  rewrite (ean_exists_bounded_denote M classic A).
  assert (E : forall x, er_formula_denote M (er_extend M x rho)
    (le (Var 0) (ren_term S t)) <-> er_order M x b).
  { intro x. apply (er_le_values M A _ _ _ x b).
    - apply er_var_eval, A.
    - apply (proj2 (enc_term_lift M rho t x b)), Hb. }
  setoid_rewrite E. reflexivity.
Qed.

Lemma enc_bounded_forall_denote M (A : er_algebra M) rho t p b :
  er_term_denote M rho t b ->
  (er_formula_denote M rho (bounded_forall t p) <->
    forall x, er_order M x b -> er_formula_denote M (er_extend M x rho) p).
Proof.
  intro Hb. change ((forall x, er_formula_denote M (er_extend M x rho)
    (le (Var 0) (ren_term S t)) ->
    er_formula_denote M (er_extend M x rho) p) <->
    forall x, er_order M x b -> er_formula_denote M (er_extend M x rho) p).
  assert (E : forall x, er_formula_denote M (er_extend M x rho)
    (le (Var 0) (ren_term S t)) <-> er_order M x b).
  { intro x. apply (er_le_values M A _ _ _ x b).
    - apply er_var_eval, A.
    - apply (proj2 (enc_term_lift M rho t x b)), Hb. }
  setoid_rewrite E. reflexivity.
Qed.

Lemma enc_eq_value M (A : er_algebra M) rho t u x :
  er_term_denote M rho t x ->
  (er_formula_denote M rho (Eq t u) <-> er_term_denote M rho u x).
Proof.
  intro Ht. split.
  - intro H. exact (proj1 (er_equal_term_evaluations M A rho t u H x) Ht).
  - intro Hu. exact (er_eq_same_value M A rho t u x Ht Hu).
Qed.

Definition enc_exp_fits M (r v : er_carrier M) :=
  forall e, er_exponent M v e -> ~ er_order M e r.

Lemma enc_exp_fits_denote M (A : er_algebra M) rho r v rv vv :
  er_term_denote M rho r rv -> er_term_denote M rho v vv ->
  (er_formula_denote M rho (Not (le (exp2 v) r)) <-> enc_exp_fits M rv vv).
Proof.
  intros Hr Hv. split.
  - intros H e He Her. apply H.
    apply (proj2 (er_le_values M A rho (exp2 v) r e rv
      (er_fn1_eval M rho 1 v vv e Hv He) Hr)), Her.
  - intros H Hle. destruct (er_unary_total M A 1 vv) as [e He].
    apply (H e He).
    exact (proj1 (er_le_values M A rho (exp2 v) r e rv
      (er_fn1_eval M rho 1 v vv e Hv He) Hr) Hle).
Qed.

Lemma enc_exp_fits_proper M (A : er_algebra M) r r' v v' :
  er_equality M r r' -> er_equality M v v' ->
  (enc_exp_fits M r v <-> enc_exp_fits M r' v').
Proof.
  intros Er Ev. unfold enc_exp_fits. split; intros H e He Her.
  - apply (H e).
    + exact (proj2 (er_unary_proper M A 1 v v' e e Ev (er_eq_refl M A e)) He).
    + exact (proj2 (er_order_proper M A e e r r' (er_eq_refl M A e) Er) Her).
  - apply (H e).
    + exact (proj1 (er_unary_proper M A 1 v v' e e Ev (er_eq_refl M A e)) He).
    + exact (proj1 (er_order_proper M A e e r r' (er_eq_refl M A e) Er) Her).
Qed.

Print Assumptions enc_bounded_exists_denote.
Print Assumptions enc_bounded_forall_denote.
Print Assumptions enc_exp_fits_denote.
