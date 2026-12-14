(** A bounded Ackermann carrier with relational V-bar.  Reusing the generic
    relational evaluator avoids selecting representatives of functional graphs.
    Symbols outside H have harmless total interpretations and cannot occur in
    accepted H formulas. *)
From Hw Require Import Syntax Theories EARelationalSemantics
  EARelationalModelLaws EANativeOrder EAAckermannBits
  EANativeFieldSemantics EANativeTowerSemantics
  EAAckermannVBarSemantics EAAckermannVBarExistence.
Unset Implicit Arguments.

Definition eah_carrier M D := { x : er_carrier M | ~ er_order M D x }.
Definition eah_value M D (x : eah_carrier M D) := proj1_sig x.

Definition eah_structure M c w n B D (z : eah_carrier M D) : ea_rel_structure :=
  {| er_carrier := eah_carrier M D;
     er_equality := fun x y => er_equality M (eah_value M D x) (eah_value M D y);
     er_zero := fun x => er_equality M (eah_value M D z) (eah_value M D x);
     er_successor := fun x y => eav_graph M c w n B (eah_value M D x) (eah_value M D y);
     er_exponent := fun x y => er_equality M (eah_value M D x) (eah_value M D y);
     er_addition := fun x _ y => er_equality M (eah_value M D x) (eah_value M D y);
     er_multiplication := fun x _ y => er_equality M (eah_value M D x) (eah_value M D y);
     er_order := fun x y => eaa_member M (eah_value M D x) (eah_value M D y);
     er_default := z |}.

Lemma eah_equality_proper M (A : er_algebra M) x x' y y' :
  er_equality M x x' -> er_equality M y y' ->
  (er_equality M x y <-> er_equality M x' y').
Proof.
  intros Hx Hy. split; intro H.
  - exact (er_eq_trans M A x' x y' (er_eq_sym M A x x' Hx)
      (er_eq_trans M A x y y' H Hy)).
  - exact (er_eq_trans M A x x' y Hx
      (er_eq_trans M A x' y' y H (er_eq_sym M A y y' Hy))).
Qed.

Theorem eah_structure_algebra M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) c w n B D (z : eah_carrier M D)
    (Htotal : forall x, ~ er_order M D x ->
      exists y, ~ er_order M D y /\ eav_graph M c w n B x y)
    (Hunique : forall x y v, eav_graph M c w n B x y ->
      eav_graph M c w n B x v -> er_equality M y v) :
  er_algebra (eah_structure M c w n B D z).
Proof.
  pose (A := er_model_algebra M HM). constructor; cbn [eah_structure].
  - intro x. exact (er_eq_refl M A (eah_value M D x)).
  - intros x y. exact (er_eq_sym M A (eah_value M D x) (eah_value M D y)).
  - intros x y v. exact (er_eq_trans M A
      (eah_value M D x) (eah_value M D y) (eah_value M D v)).
  - exists z. exact (er_eq_refl M A (eah_value M D z)).
  - intros x y Hx Hy. exact (er_eq_trans M A _ _ _ (er_eq_sym M A _ _ Hx) Hy).
  - intros x y E. exact (eah_equality_proper M A _ _ _ _ (er_eq_refl M A _) E).
  - intros [|f] [x Hx]; cbn [er_unary eah_structure eah_value].
    + destruct (Htotal x Hx) as [y [Hy HG]]. exists (exist _ y Hy). exact HG.
    + exists (exist _ x Hx). exact (er_eq_refl M A x).
  - intros [|f] x y v; cbn [er_unary eah_structure eah_value].
    + apply Hunique.
    + intros Hxy Hxv. exact (er_eq_trans M A _ _ _ (er_eq_sym M A _ _ Hxy) Hxv).
  - intros [|f] x x' y y' Ex Ey; cbn [er_unary eah_structure eah_value].
    + exact (eav_graph_proper M HM c w n B _ _ _ _ Ex Ey).
    + exact (eah_equality_proper M A _ _ _ _ Ex Ey).
  - intros [|f] x y; exists x; exact (er_eq_refl M A (eah_value M D x)).
  - intros [|f] x y v u; cbn [er_binary eah_structure eah_value];
      intros Hxv Hxu; exact (er_eq_trans M A _ _ _ (er_eq_sym M A _ _ Hxv) Hxu).
  - intros [|f] x x' y y' v v' Ex Ey Ev; cbn [er_binary eah_structure eah_value];
      exact (eah_equality_proper M A _ _ _ _ Ex Ev).
  - intros x x' y y' Ex Ey. exact (eaa_member_proper M classic HM _ _ _ _ Ex Ey).
Qed.

Lemma eah_value_bound M D (x : eah_carrier M D) : ~ er_order M D (eah_value M D x).
Proof. exact (proj2_sig x). Qed.

Lemma eah_value_le M (classic : forall P : Prop, ~~P -> P) (HM : er_model M)
    D (x : eah_carrier M D) : er_order M (eah_value M D x) D.
Proof. destruct (ean_order_total M classic HM (eah_value M D x) D) as [H|H];
  [exact H|exfalso; exact (eah_value_bound M D x H)]. Qed.

Theorem eah_tower_algebra M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) c w n B D (z : eah_carrier M D) :
  er_zero M (eah_value M D z) -> ean_field M c w (eah_value M D z) D ->
  ent_tower_trace M c w n B -> er_algebra (eah_structure M c w n B D z).
Proof.
  intros Hz Hhead Htrace. apply (eah_structure_algebra M classic HM).
  - intros x Hx. exact (eav_graph_total M classic HM c w n B
      (eah_value M D z) D x Hz Hhead Htrace Hx).
  - apply eav_graph_unique; assumption.
Qed.

Print Assumptions eah_structure_algebra.
Print Assumptions eah_value_le.
Print Assumptions eah_tower_algebra.
