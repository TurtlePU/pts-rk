(** The semiring equations and multiplication monotonicity follow from the
    original EA recurrence axioms and quantifier-free induction. *)
From Stdlib Require Import Setoid Morphisms.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeTermAlgebra EANativeTermOrder EANativeOrder EANativeAddition EANativeAdditionOrder.
Unset Implicit Arguments.

Section Multiplication.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ent_add_interchange rho a b c d :
  ent_equal M A rho (add (add a b) (add c d)) (add (add a c) (add b d)).
Proof.
  setoid_rewrite (ent_add_associative M classic HM rho a b (add c d)).
  setoid_rewrite <- (ent_add_associative M classic HM rho b c d).
  setoid_rewrite (ent_add_commutative M classic HM rho b c).
  setoid_rewrite (ent_add_associative M classic HM rho c b d).
  symmetry. apply ent_add_associative; assumption.
Qed.

Theorem ent_zero_mul rho a : ent_equal M A rho (mul zero a) zero.
Proof.
  assert (H : forall tau, er_formula_denote M tau (Eq (mul zero (Var 0)) zero)).
  { apply (ent_bounded_induction M classic HM); [reflexivity| |].
    - intro tau. apply ent_mul_zero, HM.
    - intros tau IH. change (ent_equal M A tau (mul zero (Var 0)) zero) in IH.
      change (ent_equal M A tau (mul zero (succ (Var 0))) zero).
      setoid_rewrite (ent_mul_successor M HM tau).
      setoid_rewrite (ent_add_zero M HM tau). exact IH. }
  exact (ent_valid_instance2 M A _ H rho a zero).
Qed.

Theorem ent_mul_add_left rho a b c :
  ent_equal M A rho (mul (add a b) c) (add (mul a c) (mul b c)).
Proof.
  assert (H : forall tau, er_formula_denote M tau
    (Eq (mul (add (Var 1) (Var 2)) (Var 0))
      (add (mul (Var 1) (Var 0)) (mul (Var 2) (Var 0))))).
  { apply (ent_bounded_induction M classic HM); [reflexivity| |].
    - intro tau. change (ent_equal M A tau (mul (add (Var 0) (Var 1)) zero)
        (add (mul (Var 0) zero) (mul (Var 1) zero))).
      setoid_rewrite (ent_mul_zero M HM tau). setoid_rewrite (ent_add_zero M HM tau). reflexivity.
    - intros tau IH. change (ent_equal M A tau (mul (add (Var 1) (Var 2)) (Var 0))
        (add (mul (Var 1) (Var 0)) (mul (Var 2) (Var 0)))) in IH.
      change (ent_equal M A tau (mul (add (Var 1) (Var 2)) (succ (Var 0)))
        (add (mul (Var 1) (succ (Var 0))) (mul (Var 2) (succ (Var 0))))).
      setoid_rewrite (ent_mul_successor M HM tau). setoid_rewrite IH.
      apply ent_add_interchange. }
  exact (ent_valid_instance3 M A _ H rho c a b).
Qed.

Theorem ent_one_mul rho a : ent_equal M A rho (mul one a) a.
Proof.
  assert (H : forall tau, er_formula_denote M tau (Eq (mul one (Var 0)) (Var 0))).
  { apply (ent_bounded_induction M classic HM); [reflexivity| |].
    - intro tau. apply ent_mul_zero, HM.
    - intros tau IH. change (ent_equal M A tau (mul one (Var 0)) (Var 0)) in IH.
      change (ent_equal M A tau (mul one (succ (Var 0))) (succ (Var 0))).
      setoid_rewrite (ent_mul_successor M HM tau). setoid_rewrite IH.
      unfold one. setoid_rewrite (ent_add_successor M HM tau).
      setoid_rewrite (ent_add_zero M HM tau). reflexivity. }
  exact (ent_valid_instance2 M A _ H rho a zero).
Qed.

Theorem ent_successor_mul rho a b :
  ent_equal M A rho (mul (succ a) b) (add (mul a b) b).
Proof.
  assert (E : ent_equal M A rho (succ a) (add a one)).
  { unfold one. setoid_rewrite (ent_add_successor M HM rho).
    setoid_rewrite (ent_add_zero M HM rho). reflexivity. }
  setoid_rewrite E. setoid_rewrite (ent_mul_add_left rho a one b).
  setoid_rewrite (ent_one_mul rho b). reflexivity.
Qed.

Theorem ent_mul_commutative rho a b : ent_equal M A rho (mul a b) (mul b a).
Proof.
  assert (H : forall tau, er_formula_denote M tau
    (Eq (mul (Var 1) (Var 0)) (mul (Var 0) (Var 1)))).
  { apply (ent_bounded_induction M classic HM); [reflexivity| |].
    - intro tau. change (ent_equal M A tau (mul (Var 0) zero) (mul zero (Var 0))).
      setoid_rewrite (ent_mul_zero M HM tau). setoid_rewrite (ent_zero_mul tau). reflexivity.
    - intros tau IH. change (ent_equal M A tau (mul (Var 1) (Var 0)) (mul (Var 0) (Var 1))) in IH.
      change (ent_equal M A tau (mul (Var 1) (succ (Var 0))) (mul (succ (Var 0)) (Var 1))).
      setoid_rewrite (ent_mul_successor M HM tau). setoid_rewrite (ent_successor_mul tau).
      setoid_rewrite IH. reflexivity. }
  exact (ent_valid_instance2 M A _ H rho b a).
Qed.

Theorem ent_mul_add_right rho a b c :
  ent_equal M A rho (mul a (add b c)) (add (mul a b) (mul a c)).
Proof.
  setoid_rewrite (ent_mul_commutative rho a (add b c)).
  setoid_rewrite (ent_mul_add_left rho b c a).
  setoid_rewrite (ent_mul_commutative rho b a).
  setoid_rewrite (ent_mul_commutative rho c a). reflexivity.
Qed.

Lemma ent_order_transitive rho a b c :
  ent_order M A rho a b -> ent_order M A rho b c -> ent_order M A rho a c.
Proof.
  destruct (er_term_total M A rho a) as [x Hx], (er_term_total M A rho b) as [y Hy],
    (er_term_total M A rho c) as [z Hz]. unfold ent_order.
  rewrite (er_le_values M A rho a b x y Hx Hy),
    (er_le_values M A rho b c y z Hy Hz), (er_le_values M A rho a c x z Hx Hz).
  exact (ean_order_transitive M classic HM x y z).
Qed.

Lemma ent_add_monotone rho a b c d : ent_order M A rho a c -> ent_order M A rho b d ->
  ent_order M A rho (add a b) (add c d).
Proof.
  intros Hac Hbd. apply (ent_order_transitive rho (add a b) (add c b) (add c d)).
  - exact (proj2 (ent_add_order_right M classic HM rho a c b) Hac).
  - exact (proj2 (ent_add_order_left M classic HM rho c b d) Hbd).
Qed.

Theorem ent_mul_monotone_right rho a b c : ent_order M A rho a b ->
  ent_order M A rho (mul a c) (mul b c).
Proof.
  assert (H : forall tau, er_formula_denote M tau
    (Imp (le (Var 1) (Var 2)) (le (mul (Var 1) (Var 0)) (mul (Var 2) (Var 0))))).
  { apply (ent_bounded_induction M classic HM); [reflexivity| |].
    - intro tau. change (ent_order M A tau (Var 0) (Var 1) ->
        ent_order M A tau (mul (Var 0) zero) (mul (Var 1) zero)).
      intros _. setoid_rewrite (ent_mul_zero M HM tau). apply ent_order_reflexive; assumption.
    - intros tau IH. change (ent_order M A tau (Var 1) (Var 2) ->
        ent_order M A tau (mul (Var 1) (Var 0)) (mul (Var 2) (Var 0))) in IH.
      change (ent_order M A tau (Var 1) (Var 2) ->
        ent_order M A tau (mul (Var 1) (succ (Var 0))) (mul (Var 2) (succ (Var 0)))).
      intro Hle. setoid_rewrite (ent_mul_successor M HM tau).
      apply ent_add_monotone; [now apply IH|exact Hle]. }
  exact (ent_valid_instance3 M A _ H rho c a b).
Qed.

End Multiplication.

Print Assumptions ent_mul_commutative.
Print Assumptions ent_mul_add_right.
Print Assumptions ent_mul_monotone_right.
