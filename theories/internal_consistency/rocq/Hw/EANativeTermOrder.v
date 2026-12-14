(** Order reasoning for semantic EA terms, with explicit model hypotheses. *)
From Stdlib Require Import Setoid Morphisms.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeTermAlgebra EANativeOrder.
Unset Implicit Arguments.

Definition ent_order M (A : er_algebra M) rho t u := er_formula_denote M rho (le t u).

#[global] Instance ent_order_proper M A rho :
  Proper (ent_equal M A rho ==> ent_equal M A rho ==> iff) (ent_order M A rho).
Proof. intros a b Hab c d Hcd. exact (er_rel2_congruence M A rho 0 a b c d Hab Hcd). Qed.

Theorem ent_order_reflexive M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) rho a : ent_order M (er_model_algebra M HM) rho a a.
Proof.
  pose (A := er_model_algebra M HM). destruct (er_term_total M A rho a) as [x Hx].
  exact (proj2 (er_le_values M A rho a a x x Hx Hx) (ean_order_reflexive M classic HM x)).
Qed.

Theorem ent_order_successor M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) rho a b :
  ent_order M (er_model_algebra M HM) rho a (succ b) <->
    ent_order M (er_model_algebra M HM) rho a b \/
    ent_equal M (er_model_algebra M HM) rho a (succ b).
Proof.
  pose proof (er_base_instances M (er_model_algebra M HM) (er_model_base M HM)
    10 a b _ eq_refl rho) as H.
  apply (er_iff_denote M classic rho _ _) in H.
  rewrite (er_or_denote M classic rho _ _) in H. exact H.
Qed.

Theorem ent_order_step M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) rho a b :
  ent_order M (er_model_algebra M HM) rho a b ->
  ent_order M (er_model_algebra M HM) rho a (succ b).
Proof. intro H. apply (proj2 (ent_order_successor M classic HM rho a b)). now left. Qed.

Theorem ent_successor_injective M (HM : er_model M) rho a b :
  ent_equal M (er_model_algebra M HM) rho (succ a) (succ b) ->
  ent_equal M (er_model_algebra M HM) rho a b.
Proof. exact (er_base_instances M (er_model_algebra M HM) (er_model_base M HM)
  2 a b _ eq_refl rho). Qed.

Theorem ent_successor_order M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) rho a b :
  ent_order M (er_model_algebra M HM) rho (succ a) (succ b) <->
  ent_order M (er_model_algebra M HM) rho a b.
Proof.
  pose (A := er_model_algebra M HM).
  destruct (er_term_total M A rho a) as [x Hx], (er_term_total M A rho b) as [y Hy].
  destruct (er_unary_total M A 0 x) as [sx Hsx], (er_unary_total M A 0 y) as [sy Hsy].
  unfold ent_order.
  rewrite (er_le_values M A rho (succ a) (succ b) sx sy
    (er_fn1_eval M rho 0 a x sx Hx Hsx) (er_fn1_eval M rho 0 b y sy Hy Hsy)),
    (er_le_values M A rho a b x y Hx Hy).
  symmetry. exact (ean_successor_order M classic HM x y sx sy Hsx Hsy).
Qed.

Print Assumptions ent_order_proper.
Print Assumptions ent_successor_order.
