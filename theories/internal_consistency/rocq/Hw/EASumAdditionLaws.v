(** Additive laws obtained by direct bounded-induction proofs in arbitrary
    models of the original EA theory. *)
From Hw Require Import Syntax Hilbert Theories EARelationalSemantics
  EARelationalModelLaws EARelationalRecurrences EARelationalValueHelpers
  EASumBasicLaws SumArithmeticLaws.
From Hw Require Import EANativeAddition EANativeAdditionOrder.
Unset Implicit Arguments.

Theorem eas_add_commutative M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a b c : er_addition M a b c <-> er_addition M b a c.
Proof.
  pose (A := er_model_algebra M HM). pose (rho := erv_values M a b b b).
  pose proof (ent_add_commutative M classic HM rho (Var 0) (Var 1)) as H.
  change (er_formula_denote M rho (Eq (add (Var 0) (Var 1)) (add (Var 1) (Var 0)))) in H.
  pose proof (er_equal_term_evaluations M A rho _ _ H c) as E.
  unfold add in E. repeat rewrite (erv_binary_variables M A) in E. exact E.
Qed.

Theorem eas_add_associative M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a b c z :
    (exists x, er_addition M a b x /\ er_addition M x c z) <->
    (exists y, er_addition M b c y /\ er_addition M a y z).
Proof.
  pose (A := er_model_algebra M HM). pose (rho := erv_values M a b c c).
  pose proof (ent_add_associative M classic HM rho (Var 0) (Var 1) (Var 2)) as H.
  change (er_formula_denote M rho (Eq (add (add (Var 0) (Var 1)) (Var 2))
    (add (Var 0) (add (Var 1) (Var 2))))) in H.
  pose proof (er_equal_term_evaluations M A rho _ _ H z) as E.
  unfold add in E.
  rewrite (erv_binary_right M A rho 0 _ (Var 2) c z (er_var_eval M A rho 2)),
    (erv_binary_left M A rho 0 (Var 0) _ a z (er_var_eval M A rho 0)) in E.
  setoid_rewrite (erv_binary_variables M A) in E. exact E.
Qed.

Theorem eas_add_bounds M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a b c : er_addition M a b c -> er_order M a c /\ er_order M b c.
Proof.
  intro Hsum. pose (A := er_model_algebra M HM). pose (rho := erv_values M a b b b).
  pose proof (er_fn2_eval M rho 0 (Var 0) (Var 1) a b c
    (er_var_eval M A rho 0) (er_var_eval M A rho 1) Hsum) as Hc.
  split.
  - pose proof (ent_add_lower_left M classic HM rho (Var 0) (Var 1)) as H.
    change (er_formula_denote M rho (le (Var 0) (add (Var 0) (Var 1)))) in H.
    exact (proj1 (er_le_values M A rho _ _ a c (er_var_eval M A rho 0) Hc) H).
  - pose proof (ent_add_lower_right M classic HM rho (Var 0) (Var 1)) as H.
    change (er_formula_denote M rho (le (Var 1) (add (Var 0) (Var 1)))) in H.
    exact (proj1 (er_le_values M A rho _ _ b c (er_var_eval M A rho 1) Hc) H).
Qed.

Theorem eas_add_cancel M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a b c e :
    er_addition M a b c -> er_addition M a e c -> er_equality M b e.
Proof.
  intros H1 H2. pose (A := er_model_algebra M HM). pose (rho := erv_values M a b e e).
  pose proof (ent_add_cancel_left M classic HM rho (Var 0) (Var 1) (Var 2)) as H.
  change (er_formula_denote M rho (Eq (add (Var 0) (Var 1)) (add (Var 0) (Var 2))) ->
    er_formula_denote M rho (Eq (Var 1) (Var 2))) in H.
  rewrite (er_eq_values M A rho _ _ c c
    (er_fn2_eval M rho 0 (Var 0) (Var 1) a b c
      (er_var_eval M A rho 0) (er_var_eval M A rho 1) H1)
    (er_fn2_eval M rho 0 (Var 0) (Var 2) a e c
      (er_var_eval M A rho 0) (er_var_eval M A rho 2) H2)),
    (er_eq_values M A rho _ _ b e (er_var_eval M A rho 1) (er_var_eval M A rho 2)) in H.
  apply H, er_eq_refl, A.
Qed.

Theorem eas_add_order M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a b c e v : er_addition M a b c -> er_addition M a e v ->
    (er_order M b e <-> er_order M c v).
Proof.
  intros H1 H2. pose (A := er_model_algebra M HM). pose (rho := erv_values M a b e e).
  pose proof (proj2 (er_iff_denote M classic rho
      (le (add (Var 0) (Var 1)) (add (Var 0) (Var 2))) (le (Var 1) (Var 2)))
      (ent_add_order_left M classic HM rho (Var 0) (Var 1) (Var 2))) as H.
  change (er_formula_denote M rho (Iff (le (add (Var 0) (Var 1)) (add (Var 0) (Var 2)))
    (le (Var 1) (Var 2)))) in H.
  rewrite (er_iff_denote M classic rho _ _),
    (er_le_values M A rho _ _ c v
      (er_fn2_eval M rho 0 (Var 0) (Var 1) a b c
        (er_var_eval M A rho 0) (er_var_eval M A rho 1) H1)
      (er_fn2_eval M rho 0 (Var 0) (Var 2) a e v
        (er_var_eval M A rho 0) (er_var_eval M A rho 2) H2)),
    (er_le_values M A rho _ _ b e (er_var_eval M A rho 1) (er_var_eval M A rho 2)) in H.
  symmetry. exact H.
Qed.

Theorem eas_add_decreasing M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a b c j : er_addition M a b c -> er_order M j b ->
    exists v, er_order M v c /\ er_addition M a j v.
Proof.
  intros Hsum Hj. pose (A := er_model_algebra M HM).
  destruct (er_binary_total M A 0 a j) as [v Hv]. exists v. split; [|exact Hv].
  exact (proj1 (eas_add_order M classic HM a j v b c Hv Hsum) Hj).
Qed.

Theorem eas_add_successor M (A : er_algebra M) (B : er_base_laws M) a n b c :
  er_successor M n b ->
  (er_addition M a b c <-> exists r, er_addition M a n r /\ er_successor M r c).
Proof.
  intro Hs. split.
  - intro H. destruct (er_binary_total M A 0 a n) as [r Hr]. exists r. split; [exact Hr|].
    exact (proj1 (er_add_successor_iff M A B a n b r c Hs Hr) H).
  - intros [r [Hr H]]. exact (proj2 (er_add_successor_iff M A B a n b r c Hs Hr) H).
Qed.

Theorem ea_sum_add_laws_from_interval M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) (B : er_base_laws M)
    (interval : forall a c, er_order M a c -> exists b, er_addition M a b c) :
    sum_add_laws M.
Proof.
  constructor.
  - exact (er_add_zero_iff M (er_model_algebra M HM) B).
  - exact (eas_add_commutative M classic HM).
  - exact (eas_add_associative M classic HM).
  - exact (eas_add_bounds M classic HM).
  - exact (eas_add_cancel M classic HM).
  - exact (eas_add_order M classic HM).
  - exact interval.
  - exact (eas_add_decreasing M classic HM).
  - exact (eas_add_successor M (er_model_algebra M HM) B).
Qed.

Print Assumptions eas_add_associative.
Print Assumptions eas_add_order.
Print Assumptions ea_sum_add_laws_from_interval.
