(** Addition preserves and reflects order, proved by the unchanged bounded
    induction scheme.  These are laws in every EA model, including nonstandard
    models; no standard-natural-number interpretation is used. *)
From Stdlib Require Import Setoid Morphisms.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeTermAlgebra EANativeTermOrder EANativeAddition.
Unset Implicit Arguments.

Section AdditionOrder.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem ent_add_lower_left rho a b : ent_order M A rho a (add a b).
Proof.
  assert (H : forall tau, er_formula_denote M tau (le (Var 1) (add (Var 1) (Var 0)))).
  { apply (ent_bounded_induction M classic HM); [reflexivity| |].
    - intro tau. change (ent_order M A tau (Var 0) (add (Var 0) zero)).
      setoid_rewrite (ent_add_zero M HM tau). apply ent_order_reflexive; assumption.
    - intros tau IH. change (ent_order M A tau (Var 1) (add (Var 1) (Var 0))) in IH.
      change (ent_order M A tau (Var 1) (add (Var 1) (succ (Var 0)))).
      setoid_rewrite (ent_add_successor M HM tau).
      exact (ent_order_step M classic HM tau (Var 1) (add (Var 1) (Var 0)) IH). }
  exact (ent_valid_instance2 M A _ H rho b a).
Qed.

Theorem ent_add_lower_right rho a b : ent_order M A rho b (add a b).
Proof.
  setoid_rewrite (ent_add_commutative M classic HM rho a b).
  apply ent_add_lower_left.
Qed.

Theorem ent_add_cancel_right rho a b c :
  ent_equal M A rho (add a c) (add b c) -> ent_equal M A rho a b.
Proof.
  assert (H : forall tau, er_formula_denote M tau
    (Imp (Eq (add (Var 1) (Var 0)) (add (Var 2) (Var 0))) (Eq (Var 1) (Var 2)))).
  { apply (ent_bounded_induction M classic HM); [reflexivity| |].
    - intro tau. change (ent_equal M A tau (add (Var 0) zero) (add (Var 1) zero) ->
        ent_equal M A tau (Var 0) (Var 1)).
      setoid_rewrite (ent_add_zero M HM tau). tauto.
    - intros tau IH. change (ent_equal M A tau (add (Var 1) (Var 0)) (add (Var 2) (Var 0)) ->
        ent_equal M A tau (Var 1) (Var 2)) in IH.
      change (ent_equal M A tau (add (Var 1) (succ (Var 0))) (add (Var 2) (succ (Var 0))) ->
        ent_equal M A tau (Var 1) (Var 2)).
      setoid_rewrite (ent_add_successor M HM tau). intro E. apply IH.
      exact (ent_successor_injective M HM tau (add (Var 1) (Var 0)) (add (Var 2) (Var 0)) E). }
  exact (ent_valid_instance3 M A _ H rho c a b).
Qed.

Theorem ent_add_cancel_left rho a b c :
  ent_equal M A rho (add a b) (add a c) -> ent_equal M A rho b c.
Proof.
  intro H. apply (ent_add_cancel_right rho b c a).
  setoid_rewrite (ent_add_commutative M classic HM rho b a).
  setoid_rewrite (ent_add_commutative M classic HM rho c a). exact H.
Qed.

Theorem ent_add_order_right rho a b c :
  ent_order M A rho (add a c) (add b c) <-> ent_order M A rho a b.
Proof.
  assert (H : forall tau, er_formula_denote M tau
    (Iff (le (add (Var 1) (Var 0)) (add (Var 2) (Var 0))) (le (Var 1) (Var 2)))).
  { apply (ent_bounded_induction M classic HM); [reflexivity| |].
    - intro tau. change (er_formula_denote M tau
        (Iff (le (add (Var 0) zero) (add (Var 1) zero)) (le (Var 0) (Var 1)))).
      rewrite (er_iff_denote M classic). change (ent_order M A tau
        (add (Var 0) zero) (add (Var 1) zero) <-> ent_order M A tau (Var 0) (Var 1)).
      setoid_rewrite (ent_add_zero M HM tau). reflexivity.
    - intros tau IH. apply (er_iff_denote M classic tau _ _) in IH.
      change (er_formula_denote M tau
        (Iff (le (add (Var 1) (succ (Var 0))) (add (Var 2) (succ (Var 0))))
          (le (Var 1) (Var 2)))).
      rewrite (er_iff_denote M classic). change (ent_order M A tau
        (add (Var 1) (succ (Var 0))) (add (Var 2) (succ (Var 0))) <->
        ent_order M A tau (Var 1) (Var 2)).
      setoid_rewrite (ent_add_successor M HM tau).
      transitivity (ent_order M A tau (add (Var 1) (Var 0)) (add (Var 2) (Var 0))).
      + exact (ent_successor_order M classic HM tau (add (Var 1) (Var 0)) (add (Var 2) (Var 0))).
      + exact IH. }
  exact (proj1 (er_iff_denote M classic rho _ _)
    (ent_valid_instance3 M A _ H rho c a b)).
Qed.

Theorem ent_add_order_left rho a b c :
  ent_order M A rho (add a b) (add a c) <-> ent_order M A rho b c.
Proof.
  setoid_rewrite (ent_add_commutative M classic HM rho a b).
  setoid_rewrite (ent_add_commutative M classic HM rho a c).
  apply ent_add_order_right.
Qed.

End AdditionOrder.

Print Assumptions ent_add_lower_left.
Print Assumptions ent_add_cancel_left.
Print Assumptions ent_add_order_left.
