(** Ordinary order laws of every model of the original EA calculus,
    proved by direct Rocq induction on the original bounded formulas. *)
From Hw Require Import Syntax Hilbert Theories EARelationalSemantics
  EARelationalModelLaws EARelationalRecurrences EARelationalValueHelpers SumArithmeticLaws.
From Hw Require Import EANativeOrder EANativePredecessor.
Unset Implicit Arguments.

Theorem eas_order_reflexive M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a : er_order M a a.
Proof. exact (ean_order_reflexive M classic HM a). Qed.

Theorem eas_order_transitive M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a b c : er_order M a b -> er_order M b c -> er_order M a c.
Proof. exact (ean_order_transitive M classic HM a b c). Qed.

Theorem eas_order_antisymmetric M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a b : er_order M a b -> er_order M b a -> er_equality M a b.
Proof. exact (ean_order_antisymmetric M classic HM a b). Qed.

Theorem eas_zero_le M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) z a : er_zero M z -> er_order M z a.
Proof. exact (ean_zero_le M classic HM z a). Qed.

Theorem eas_successor_le M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a b : er_successor M a b -> er_order M a b.
Proof. exact (ean_successor_le M classic HM a b). Qed.

Theorem eas_successor_strict M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a b : er_successor M a b -> ~ er_order M b a.
Proof. exact (ean_successor_strict M classic HM a b). Qed.

Theorem eas_order_total M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a b : er_order M a b \/ er_order M b a.
Proof. exact (ean_order_total M classic HM a b). Qed.

Theorem eas_predecessor M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) b : ~ er_zero M b -> exists a, er_successor M a b.
Proof. exact (ean_predecessor M classic HM b). Qed.

Theorem eas_successor_below M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a b : er_order M a b -> ~ er_equality M a b ->
    exists s, er_successor M a s /\ er_order M s b.
Proof. exact (ean_successor_below M classic HM a b). Qed.

Theorem ea_sum_basic_laws M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) (B : er_base_laws M) : sum_basic_laws M.
Proof.
  pose (A := er_model_algebra M HM). constructor.
  - exact (er_eq_refl M A).
  - exact (er_eq_sym M A).
  - exact (er_eq_trans M A).
  - exact (er_zero_total M A).
  - exact (er_zero_proper M A).
  - exact (er_unary_proper M A).
  - exact (er_binary_proper M A).
  - exact (er_order_proper M A).
  - exact (er_unary_unique M A).
  - exact (er_binary_unique M A).
  - exact (eas_order_reflexive M classic HM).
  - exact (eas_order_transitive M classic HM).
  - exact (eas_order_antisymmetric M classic HM).
  - exact (eas_order_total M classic HM).
  - exact (eas_zero_le M classic HM).
  - intros a z Hz Haz. apply (proj2 (er_zero_proper M A a z
      (proj1 (erb_order_zero M B a z Hz) Haz))), Hz.
  - exact (eas_successor_le M classic HM).
  - exact (eas_successor_strict M classic HM).
  - exact (erb_order_successor M B).
  - exact (eas_predecessor M classic HM).
  - exact (eas_successor_below M classic HM).
Qed.

Print Assumptions eas_order_total.
Print Assumptions eas_predecessor.
Print Assumptions ea_sum_basic_laws.
