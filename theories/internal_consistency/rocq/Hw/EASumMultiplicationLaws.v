(** Multiplicative laws in the original EA model, with explicit graph
    witnesses for every intermediate value. *)
From Hw Require Import Syntax Hilbert Theories EARelationalSemantics
  EARelationalModelLaws EARelationalRecurrences EARelationalValueHelpers
  EASumBasicLaws EASumAdditionLaws SumArithmeticLaws.
From Hw Require Import EANativeMultiplication EANativeOrder EANativePredecessor EANativeModelLaws.
Unset Implicit Arguments.

Theorem eas_mul_commutative M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a b c : er_multiplication M a b c <-> er_multiplication M b a c.
Proof.
  pose (A := er_model_algebra M HM). pose (rho := erv_values M a b b b).
  pose proof (ent_mul_commutative M classic HM rho (Var 0) (Var 1)) as H.
  change (er_formula_denote M rho (Eq (mul (Var 0) (Var 1)) (mul (Var 1) (Var 0)))) in H.
  pose proof (er_equal_term_evaluations M A rho _ _ H c) as E.
  unfold mul in E. repeat rewrite (erv_binary_variables M A) in E. exact E.
Qed.

Theorem eas_mul_distributive M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a b c t z : er_addition M b c t ->
    (er_multiplication M a t z <-> exists u v,
      er_multiplication M a b u /\ er_multiplication M a c v /\ er_addition M u v z).
Proof.
  intro Hsum. pose (A := er_model_algebra M HM). pose (rho := erv_values M a b c c).
  pose proof (ent_mul_add_right M classic HM rho (Var 0) (Var 1) (Var 2)) as H.
  change (er_formula_denote M rho (Eq (mul (Var 0) (add (Var 1) (Var 2)))
    (add (mul (Var 0) (Var 1)) (mul (Var 0) (Var 2))))) in H.
  pose proof (er_equal_term_evaluations M A rho _ _ H z) as E.
  unfold mul, add in E.
  rewrite (erv_binary M A rho 1 (Var 0) (Fn2 0 (Var 1) (Var 2)) a t z
    (er_var_eval M A rho 0)
    (er_fn2_eval M rho 0 (Var 1) (Var 2) b c t
      (er_var_eval M A rho 1) (er_var_eval M A rho 2) Hsum)) in E.
  change (er_multiplication M a t z <-> exists u v,
    er_term_denote M rho (Fn2 1 (Var 0) (Var 1)) u /\
    er_term_denote M rho (Fn2 1 (Var 0) (Var 2)) v /\ er_addition M u v z) in E.
  setoid_rewrite (erv_binary_variables M A) in E. exact E.
Qed.

Theorem eas_nonzero_one_le M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) z one b : er_zero M z -> er_successor M z one ->
    ~ er_zero M b -> er_order M one b.
Proof.
  intros Hz Hone Hnz. destruct (ean_predecessor M classic HM b Hnz) as [n Hn].
  apply (proj1 (ean_successor_order M classic HM z n one b Hone Hn)).
  exact (ean_zero_le M classic HM z n Hz).
Qed.

Theorem eas_mul_bound M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a b c : er_multiplication M a b c -> ~ er_zero M b -> er_order M a c.
Proof.
  intros Hmul Hnz. pose (A := er_model_algebra M HM).
  destruct (ean_predecessor M classic HM b Hnz) as [n Hn].
  destruct (er_binary_total M A 1 a n) as [r Hr].
  pose proof (proj1 (er_mul_successor_iff M A (ean_model_base_laws M classic HM)
    a n b r c Hn Hr) Hmul) as Hsum.
  exact (proj2 (eas_add_bounds M classic HM r a c Hsum)).
Qed.

Theorem eas_mul_monotone M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a b d u v : er_order M a b ->
    er_multiplication M a d u -> er_multiplication M b d v -> er_order M u v.
Proof.
  intros Hab Hu Hv. pose (A := er_model_algebra M HM). pose (rho := erv_values M a b d d).
  pose proof (ent_mul_monotone_right M classic HM rho (Var 0) (Var 1) (Var 2)) as H.
  change (er_formula_denote M rho (le (Var 0) (Var 1)) ->
    er_formula_denote M rho (le (mul (Var 0) (Var 2)) (mul (Var 1) (Var 2)))) in H.
  rewrite (er_le_values M A rho _ _ a b (er_var_eval M A rho 0) (er_var_eval M A rho 1)),
    (er_le_values M A rho _ _ u v
      (er_fn2_eval M rho 1 (Var 0) (Var 2) a d u
        (er_var_eval M A rho 0) (er_var_eval M A rho 2) Hu)
      (er_fn2_eval M rho 1 (Var 1) (Var 2) b d v
        (er_var_eval M A rho 1) (er_var_eval M A rho 2) Hv)) in H.
  exact (H Hab).
Qed.

Theorem eas_mul_decreasing M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a b c a' b' : er_multiplication M a b c ->
    er_order M a' a -> er_order M b' b ->
    exists c', er_order M c' c /\ er_multiplication M a' b' c'.
Proof.
  intros Hmul Ha Hb. pose (A := er_model_algebra M HM).
  destruct (er_binary_total M A 1 a' b') as [c' Hc'].
  destruct (er_binary_total M A 1 a b') as [v Hv]. exists c'. split; [|exact Hc'].
  apply (eas_order_transitive M classic HM c' v c).
  - exact (eas_mul_monotone M classic HM a' a b' c' v Ha Hc' Hv).
  - apply (eas_mul_monotone M classic HM b' b a v c Hb).
    + exact (proj1 (eas_mul_commutative M classic HM a b' v) Hv).
    + exact (proj1 (eas_mul_commutative M classic HM a b c) Hmul).
Qed.

Theorem eas_mul_successor M (A : er_algebra M) (B : er_base_laws M) a n b c :
  er_successor M n b ->
  (er_multiplication M a b c <-> exists r, er_multiplication M a n r /\ er_addition M r a c).
Proof.
  intro Hs. split.
  - intro H. destruct (er_binary_total M A 1 a n) as [r Hr]. exists r. split; [exact Hr|].
    exact (proj1 (er_mul_successor_iff M A B a n b r c Hs Hr) H).
  - intros [r [Hr H]]. exact (proj2 (er_mul_successor_iff M A B a n b r c Hs Hr) H).
Qed.

Theorem ea_sum_mul_laws M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) (B : er_base_laws M) : sum_mul_laws M.
Proof.
  constructor.
  - exact (er_mul_zero_iff M (er_model_algebra M HM) B).
  - exact (eas_mul_commutative M classic HM).
  - exact (eas_mul_distributive M classic HM).
  - exact (eas_mul_bound M classic HM).
  - exact (eas_mul_decreasing M classic HM).
  - exact (eas_mul_successor M (er_model_algebra M HM) B).
Qed.

Print Assumptions eas_mul_distributive.
Print Assumptions eas_mul_bound.
Print Assumptions ea_sum_mul_laws.
