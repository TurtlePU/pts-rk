(** Reading the ten original EA axioms as value laws.  This is the converse
    of [er_base_laws_sound], using no arithmetic theorem certificates. *)
From Hw Require Import Syntax Theories EARelationalSemantics
  EARelationalModelLaws EARelationalValueHelpers.
Unset Implicit Arguments.

Theorem ean_model_base_laws M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) : er_base_laws M.
Proof.
  pose (A := er_model_algebra M HM). constructor.
  - intros x sx z Hsx Hz E.
    pose (rho := fun _ : nat => x).
    pose proof (er_model_base M HM 1 _ eq_refl rho) as H.
    apply H. apply (proj2 (er_eq_values M A rho (succ (Var 0)) zero sx z
      (er_fn1_eval M rho 0 (Var 0) x sx (er_var_eval M A rho 0) Hsx) Hz)).
    exact E.
  - intros x y sx sy Hsx Hsy E. pose (rho := erv_values M x y y y).
    pose proof (er_model_base M HM 2 _ eq_refl rho) as H.
    apply (proj1 (er_eq_values M A rho (Var 0) (Var 1) x y
      (er_var_eval M A rho 0) (er_var_eval M A rho 1))). apply H.
    apply (proj2 (er_eq_values M A rho (succ (Var 0)) (succ (Var 1)) sx sy
      (er_fn1_eval M rho 0 (Var 0) x sx (er_var_eval M A rho 0) Hsx)
      (er_fn1_eval M rho 0 (Var 1) y sy (er_var_eval M A rho 1) Hsy))). exact E.
  - intros x z r Hz Hr. pose (rho := fun _ : nat => x).
    pose proof (er_model_base M HM 3 _ eq_refl rho) as H.
    apply (proj1 (er_eq_values M A rho (add (Var 0) zero) (Var 0) r x
      (er_fn2_eval M rho 0 (Var 0) zero x z r (er_var_eval M A rho 0) Hz Hr)
      (er_var_eval M A rho 0))). exact H.
  - intros x y sy xy lhs rhs Hsy Hxy Hl Hr. pose (rho := erv_values M x y y y).
    pose proof (er_model_base M HM 4 _ eq_refl rho) as H.
    apply (proj1 (er_eq_values M A rho (add (Var 0) (succ (Var 1)))
      (succ (add (Var 0) (Var 1))) lhs rhs
      (er_fn2_eval M rho 0 (Var 0) (succ (Var 1)) x sy lhs
        (er_var_eval M A rho 0)
        (er_fn1_eval M rho 0 (Var 1) y sy (er_var_eval M A rho 1) Hsy) Hl)
      (er_fn1_eval M rho 0 (add (Var 0) (Var 1)) xy rhs
        (er_fn2_eval M rho 0 (Var 0) (Var 1) x y xy
          (er_var_eval M A rho 0) (er_var_eval M A rho 1) Hxy) Hr))). exact H.
  - intros x z r Hz Hr. pose (rho := fun _ : nat => x).
    pose proof (er_model_base M HM 5 _ eq_refl rho) as H.
    apply (proj1 (er_eq_values M A rho (mul (Var 0) zero) zero r z
      (er_fn2_eval M rho 1 (Var 0) zero x z r (er_var_eval M A rho 0) Hz Hr) Hz)). exact H.
  - intros x y sy xy lhs rhs Hsy Hxy Hl Hr. pose (rho := erv_values M x y y y).
    pose proof (er_model_base M HM 6 _ eq_refl rho) as H.
    apply (proj1 (er_eq_values M A rho (mul (Var 0) (succ (Var 1)))
      (add (mul (Var 0) (Var 1)) (Var 0)) lhs rhs
      (er_fn2_eval M rho 1 (Var 0) (succ (Var 1)) x sy lhs
        (er_var_eval M A rho 0)
        (er_fn1_eval M rho 0 (Var 1) y sy (er_var_eval M A rho 1) Hsy) Hl)
      (er_fn2_eval M rho 0 (mul (Var 0) (Var 1)) (Var 0) xy x rhs
        (er_fn2_eval M rho 1 (Var 0) (Var 1) x y xy
          (er_var_eval M A rho 0) (er_var_eval M A rho 1) Hxy)
        (er_var_eval M A rho 0) Hr))). exact H.
  - intros z one e Hz Hs He. pose (rho := fun _ : nat => z).
    pose proof (er_model_base M HM 7 _ eq_refl rho) as H.
    apply (proj1 (er_eq_values M A rho (exp2 zero) (succ zero) e one
      (er_fn1_eval M rho 1 zero z e Hz He) (er_fn1_eval M rho 0 zero z one Hz Hs))). exact H.
  - intros x sx ex esx sum Hsx Hex Hesx Hsum. pose (rho := fun _ : nat => x).
    pose proof (er_model_base M HM 8 _ eq_refl rho) as H.
    pose proof (er_fn1_eval M rho 1 (Var 0) x ex (er_var_eval M A rho 0) Hex) as Hexp.
    apply (proj1 (er_eq_values M A rho (exp2 (succ (Var 0)))
      (add (exp2 (Var 0)) (exp2 (Var 0))) esx sum
      (er_fn1_eval M rho 1 (succ (Var 0)) sx esx
        (er_fn1_eval M rho 0 (Var 0) x sx (er_var_eval M A rho 0) Hsx) Hesx)
      (er_fn2_eval M rho 0 (exp2 (Var 0)) (exp2 (Var 0)) ex ex sum Hexp Hexp Hsum))). exact H.
  - intros x z Hz. pose (rho := fun _ : nat => x).
    pose proof (er_model_base M HM 9 _ eq_refl rho) as H.
    apply (er_iff_denote M classic rho _ _) in H.
    rewrite (er_le_values M A rho (Var 0) zero x z (er_var_eval M A rho 0) Hz),
      (er_eq_values M A rho (Var 0) zero x z (er_var_eval M A rho 0) Hz) in H. exact H.
  - intros x y sy Hsy. pose (rho := erv_values M x y y y).
    pose proof (er_model_base M HM 10 _ eq_refl rho) as H.
    apply (er_iff_denote M classic rho _ _) in H.
    rewrite (er_or_denote M classic rho _ _),
      (er_le_values M A rho (Var 0) (succ (Var 1)) x sy (er_var_eval M A rho 0)
        (er_fn1_eval M rho 0 (Var 1) y sy (er_var_eval M A rho 1) Hsy)),
      (er_le_values M A rho (Var 0) (Var 1) x y (er_var_eval M A rho 0) (er_var_eval M A rho 1)),
      (er_eq_values M A rho (Var 0) (succ (Var 1)) x sy (er_var_eval M A rho 0)
        (er_fn1_eval M rho 0 (Var 1) y sy (er_var_eval M A rho 1) Hsy)) in H. exact H.
Qed.

Print Assumptions ean_model_base_laws.
