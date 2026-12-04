(** Formula-indexed induction in the original EA models.  The recognizer
    [delta0b TEA] is the unchanged object-language guard.  In particular this
    interface does not postulate induction for arbitrary semantic predicates. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Theories EARelationalSemantics
  EARelationalModelLaws EARelationalRecurrences EARelationalValueHelpers.
Unset Implicit Arguments.

Theorem ean_formula_induction M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) p : delta0b TEA p = true -> er_formula_induction M p.
Proof.
  intros Hp rho Hz Hs x.
  pose (A := er_model_algebra M HM).
  pose proof (er_model_induction M HM p Hp rho) as HI.
  unfold induction_formula in HI.
  change (er_formula_denote M rho
    (And (subst0 zero p) (All (Imp p (subst succ_subst p)))) ->
    forall y, er_formula_denote M (er_extend M y rho) p) in HI.
  apply HI. apply (proj2 (er_and_denote M classic rho _ _)). split.
  - destruct (er_zero_total M A) as [z Hzero].
    apply (proj2 (er_subst0_value M A rho p zero z Hzero)). now apply Hz.
  - intro y. intro Hy. destruct (er_unary_total M A 0 y) as [sy Hsy].
    apply (proj2 (er_succ_subst_value M A rho p y sy Hsy)).
    exact (Hs y sy Hsy Hy).
Qed.

Definition ean_bounded_definable M (P : er_carrier M -> Prop) : Prop :=
  exists p rho, delta0b TEA p = true /\
    forall x, er_formula_denote M (er_extend M x rho) p <-> P x.

Theorem ean_definable_induction M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) (P : er_carrier M -> Prop) :
  ean_bounded_definable M P ->
  (forall z, er_zero M z -> P z) ->
  (forall x y, er_successor M x y -> P x -> P y) -> forall x, P x.
Proof.
  intros [p [rho [Hp HE]]] Hz Hs x. apply (proj1 (HE x)).
  apply (ean_formula_induction M classic HM p Hp rho).
  - intros z Hzero. apply (proj2 (HE z)). now apply Hz.
  - intros y sy Hsucc Hy. apply (proj2 (HE sy)).
    apply (Hs y sy Hsucc), (proj1 (HE y)), Hy.
Qed.

(** Canonical bounded existentials are written with the exact accepted
    [Not (All (Imp ... (Not ...)))] shape. *)
Definition ean_exists_bounded (bound : term) (body : formula) :=
  Not (All (Imp (le (Var 0) bound) (Not body))).

Theorem ean_exists_bounded_denote M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) rho bound body :
  er_formula_denote M rho (ean_exists_bounded bound body) <->
  exists x, er_formula_denote M (er_extend M x rho) (le (Var 0) bound) /\
    er_formula_denote M (er_extend M x rho) body.
Proof.
  change ((~ forall x,
    er_formula_denote M (er_extend M x rho) (le (Var 0) bound) ->
    ~ er_formula_denote M (er_extend M x rho) body) <->
    exists x, er_formula_denote M (er_extend M x rho) (le (Var 0) bound) /\
      er_formula_denote M (er_extend M x rho) body).
  split.
  - intro H. apply classic. intro Hnone. apply H. intros x Hbound Hbody.
    apply Hnone. exists x. auto.
  - intros [x [Hbound Hbody]] Hnone. exact (Hnone x Hbound Hbody).
Qed.

Lemma ean_eq_variables M (A : er_algebra M) rho i j :
  er_formula_denote M rho (Eq (Var i) (Var j)) <->
  er_equality M (rho i) (rho j).
Proof. exact (er_eq_values M A rho (Var i) (Var j) (rho i) (rho j)
  (er_var_eval M A rho i) (er_var_eval M A rho j)). Qed.

Lemma ean_le_variables M (A : er_algebra M) rho i j :
  er_formula_denote M rho (le (Var i) (Var j)) <->
  er_order M (rho i) (rho j).
Proof. exact (er_le_values M A rho (Var i) (Var j) (rho i) (rho j)
  (er_var_eval M A rho i) (er_var_eval M A rho j)). Qed.

Print Assumptions ean_formula_induction.
Print Assumptions ean_definable_induction.
Print Assumptions ean_exists_bounded_denote.
