(** Evaluation interfaces for transporting checked functional EA theorems
    into ordinary laws about their total relational arithmetic graphs. *)
From Hw Require Import Syntax EARelationalSemantics EARelationalModelLaws.
Unset Implicit Arguments.

Lemma erv_unary M (A : er_algebra M) rho f t x y :
  er_term_denote M rho t x ->
  (er_term_denote M rho (Fn1 f t) y <-> er_unary M f x y).
Proof.
  intro Hx. split.
  - intros [u [Hu Hy]].
    apply (proj1 (er_unary_proper M A f u x y y
      (er_term_unique M A rho t u x Hu Hx) (er_eq_refl M A y))), Hy.
  - intro H. exists x. auto.
Qed.

Lemma erv_binary M (A : er_algebra M) rho f t u x y z :
  er_term_denote M rho t x -> er_term_denote M rho u y ->
  (er_term_denote M rho (Fn2 f t u) z <-> er_binary M f x y z).
Proof.
  intros Hx Hy. split.
  - intros [a [b [Ha [Hb H]]]].
    apply (proj1 (er_binary_proper M A f a x b y z z
      (er_term_unique M A rho t a x Ha Hx)
      (er_term_unique M A rho u b y Hb Hy) (er_eq_refl M A z))), H.
  - intro H. exists x,y. auto.
Qed.

Lemma erv_binary_left M (A : er_algebra M) rho f t u x z :
  er_term_denote M rho t x ->
  (er_term_denote M rho (Fn2 f t u) z <->
   exists y, er_term_denote M rho u y /\ er_binary M f x y z).
Proof.
  intro Hx. split.
  - intros [a [b [Ha [Hb H]]]]. exists b. split; [exact Hb|].
    apply (proj1 (er_binary_proper M A f a x b b z z
      (er_term_unique M A rho t a x Ha Hx)
      (er_eq_refl M A b) (er_eq_refl M A z))), H.
  - intros [y [Hy H]]. exists x,y. auto.
Qed.

Lemma erv_binary_right M (A : er_algebra M) rho f t u y z :
  er_term_denote M rho u y ->
  (er_term_denote M rho (Fn2 f t u) z <->
   exists x, er_term_denote M rho t x /\ er_binary M f x y z).
Proof.
  intro Hy. split.
  - intros [a [b [Ha [Hb H]]]]. exists a. split; [exact Ha|].
    apply (proj1 (er_binary_proper M A f a a b y z z
      (er_eq_refl M A a) (er_term_unique M A rho u b y Hb Hy)
      (er_eq_refl M A z))), H.
  - intros [x [Hx H]]. exists x,y. auto.
Qed.

Lemma erv_binary_variables M (A : er_algebra M) rho f i j z :
  er_term_denote M rho (Fn2 f (Var i) (Var j)) z <->
  er_binary M f (rho i) (rho j) z.
Proof. apply (erv_binary M A); apply er_var_eval, A. Qed.

Lemma erv_unary_variable M (A : er_algebra M) rho f i z :
  er_term_denote M rho (Fn1 f (Var i)) z <-> er_unary M f (rho i) z.
Proof. apply (erv_unary M A), er_var_eval, A. Qed.

Definition erv_values M (a b c d : er_carrier M) : er_valuation M :=
  fun i => match i with 0 => a | 1 => b | 2 => c | 3 => d | _ => er_default M end.

Print Assumptions erv_unary.
Print Assumptions erv_binary.
Print Assumptions erv_binary_left.
Print Assumptions erv_binary_right.
