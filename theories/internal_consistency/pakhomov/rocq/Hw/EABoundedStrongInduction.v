(** Strong induction is derived from bounded least-witness search, and is
    available only for an explicitly witnessed original-EA Delta0 predicate. *)
From Hw Require Import Syntax Theories EARelationalSemantics EANativeInduction
  EANativeOrder EAAckermannHierarchySearch.
Unset Implicit Arguments.

Theorem ean_bounded_strong_induction M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) (P : er_carrier M -> Prop) :
  ean_bounded_definable M P ->
  (forall x, (forall y, ~er_order M x y -> P y) -> P x) -> forall x, P x.
Proof.
  intros [p [rho [Hp HE]]] Hstep x. apply classic. intro Hx.
  assert (HN : forall a, er_formula_denote M (er_extend M a rho) (Not p) <-> ~P a).
  { intro a. cbn [er_formula_denote]. now rewrite HE. }
  destruct (eah_bounded_minimum M classic HM (Not p) rho x Hp (proj2 (HN x) Hx))
    as [m [Hmx [Hm Hmin]]].
  apply (proj1 (HN m) Hm). apply Hstep. intros y Hy. apply classic. intro Hnot.
  apply Hy, Hmin; [|exact (proj2 (HN y) Hnot)].
  apply (ean_order_transitive M classic HM y m x); [|exact Hmx].
  destruct (ean_order_total M classic HM y m); tauto.
Qed.

Print Assumptions ean_bounded_strong_induction.
