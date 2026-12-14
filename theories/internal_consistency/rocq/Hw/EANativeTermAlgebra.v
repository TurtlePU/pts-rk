(** Ordinary equational reasoning about the terms of a choice-free EA model.
    The setoid below is semantic equality of term evaluations, not a choice
    of carrier representatives.  Bounded induction remains formula indexed. *)
From Stdlib Require Import Setoid Morphisms RelationClasses.
From Hw Require Import Syntax Theories EARelationalSemantics
  EARelationalModelLaws EANativeInduction.
Unset Implicit Arguments.

Definition ent_equal M (A : er_algebra M) rho (t u : term) :=
  er_formula_denote M rho (Eq t u).

#[global] Instance ent_equivalence M A rho : Equivalence (ent_equal M A rho).
Proof.
  constructor.
  - intro a. apply er_eq_reflexive, A.
  - intros a b H. exact (er_eq_euclidean M A rho a b a H (er_eq_reflexive M A rho a)).
  - intros a b c Hab Hbc. apply (er_eq_euclidean M A rho b a c); [|exact Hbc].
    exact (er_eq_euclidean M A rho a b a Hab (er_eq_reflexive M A rho a)).
Qed.

#[global] Instance ent_unary_proper M A rho f :
  Proper (ent_equal M A rho ==> ent_equal M A rho) (Fn1 f).
Proof. intros a b H. exact (er_fn1_congruence M A rho f a b H). Qed.
#[global] Instance ent_binary_proper M A rho f :
  Proper (ent_equal M A rho ==> ent_equal M A rho ==> ent_equal M A rho) (Fn2 f).
Proof. intros a b H c d H'. exact (er_fn2_congruence M A rho f a b c d H H'). Qed.
#[global] Instance ent_successor_proper M A rho :
  Proper (ent_equal M A rho ==> ent_equal M A rho) succ.
Proof. apply ent_unary_proper. Qed.
#[global] Instance ent_addition_proper M A rho :
  Proper (ent_equal M A rho ==> ent_equal M A rho ==> ent_equal M A rho) add.
Proof. apply ent_binary_proper. Qed.
#[global] Instance ent_multiplication_proper M A rho :
  Proper (ent_equal M A rho ==> ent_equal M A rho ==> ent_equal M A rho) mul.
Proof. apply ent_binary_proper. Qed.
#[global] Instance ent_exponent_proper M A rho :
  Proper (ent_equal M A rho ==> ent_equal M A rho) exp2.
Proof. apply ent_unary_proper. Qed.

Lemma ent_add_zero M (HM : er_model M) rho a :
  ent_equal M (er_model_algebra M HM) rho (add a zero) a.
Proof. exact (er_base_instances M (er_model_algebra M HM) (er_model_base M HM)
  3 a zero _ eq_refl rho). Qed.
Lemma ent_add_successor M (HM : er_model M) rho a b :
  ent_equal M (er_model_algebra M HM) rho (add a (succ b)) (succ (add a b)).
Proof. exact (er_base_instances M (er_model_algebra M HM) (er_model_base M HM)
  4 a b _ eq_refl rho). Qed.
Lemma ent_mul_zero M (HM : er_model M) rho a :
  ent_equal M (er_model_algebra M HM) rho (mul a zero) zero.
Proof. exact (er_base_instances M (er_model_algebra M HM) (er_model_base M HM)
  5 a zero _ eq_refl rho). Qed.
Lemma ent_mul_successor M (HM : er_model M) rho a b :
  ent_equal M (er_model_algebra M HM) rho (mul a (succ b)) (add (mul a b) a).
Proof. exact (er_base_instances M (er_model_algebra M HM) (er_model_base M HM)
  6 a b _ eq_refl rho). Qed.
Lemma ent_exp_zero M (HM : er_model M) rho :
  ent_equal M (er_model_algebra M HM) rho (exp2 zero) one.
Proof. exact (er_model_base M HM 7 _ eq_refl rho). Qed.
Lemma ent_exp_successor M (HM : er_model M) rho a :
  ent_equal M (er_model_algebra M HM) rho (exp2 (succ a)) (add (exp2 a) (exp2 a)).
Proof. exact (er_base_instances M (er_model_algebra M HM) (er_model_base M HM)
  8 a zero _ eq_refl rho). Qed.

Theorem ent_bounded_induction M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) p : delta0b TEA p = true ->
  (forall rho, er_formula_denote M rho (subst0 zero p)) ->
  (forall rho, er_formula_denote M rho p ->
    er_formula_denote M rho (subst succ_subst p)) ->
  forall rho, er_formula_denote M rho p.
Proof.
  intros Hp Hzero Hstep rho. pose (tau := fun n => rho (S n)).
  pose proof (er_model_induction M HM p Hp tau) as HI.
  assert (H : er_formula_denote M (er_extend M (rho 0) tau) p).
  { apply HI. apply (proj2 (er_and_denote M classic tau _ _)). split.
    - apply Hzero.
    - intro x. exact (Hstep (er_extend M x tau)). }
  assert (E : forall n, er_equality M (er_extend M (rho 0) tau n) (rho n)).
  { intros [|n]; apply er_eq_refl, (er_model_algebra M HM). }
  exact (proj1 (er_formula_valuation_proper M (er_model_algebra M HM) p
    (er_extend M (rho 0) tau) rho E) H).
Qed.

Definition ent_subst2 (a b : term) n :=
  match n with 0 => a | 1 => b | _ => Var n end.

Theorem ent_valid_instance2 M (A : er_algebra M) p :
  (forall rho, er_formula_denote M rho p) -> forall rho a b,
  er_formula_denote M rho (subst (ent_subst2 a b) p).
Proof.
  intros H rho a b.
  destruct (er_term_total M A rho a) as [x Hx], (er_term_total M A rho b) as [y Hy].
  pose (tau := fun n => match n with 0 => x | 1 => y | _ => rho n end).
  assert (E : forall n, er_term_denote M rho (ent_subst2 a b n) (tau n)).
  { intros [|[|n]]; cbn [ent_subst2 tau]; [exact Hx|exact Hy|apply er_var_eval, A]. }
  exact (proj2 (er_formula_denote_subst M A rho tau (ent_subst2 a b) p E) (H tau)).
Qed.

Definition ent_subst3 (a b c : term) n :=
  match n with 0 => a | 1 => b | 2 => c | _ => Var n end.

Theorem ent_valid_instance3 M (A : er_algebra M) p :
  (forall rho, er_formula_denote M rho p) -> forall rho a b c,
  er_formula_denote M rho (subst (ent_subst3 a b c) p).
Proof.
  intros H rho a b c.
  destruct (er_term_total M A rho a) as [x Hx], (er_term_total M A rho b) as [y Hy],
    (er_term_total M A rho c) as [z Hz].
  pose (tau := fun n => match n with 0 => x | 1 => y | 2 => z | _ => rho n end).
  assert (E : forall n, er_term_denote M rho (ent_subst3 a b c n) (tau n)).
  { intros [|[|[|n]]]; cbn [ent_subst3 tau]; [exact Hx|exact Hy|exact Hz|apply er_var_eval, A]. }
  exact (proj2 (er_formula_denote_subst M A rho tau (ent_subst3 a b c) p E) (H tau)).
Qed.

Print Assumptions ent_equivalence.
Print Assumptions ent_bounded_induction.
Print Assumptions ent_valid_instance3.
