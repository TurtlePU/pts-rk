(** Handwritten addition equations.  Each induction below is on a displayed
    quantifier-free formula accepted by the original EA induction guard. *)
From Stdlib Require Import Setoid Morphisms.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EARelationalRecurrences EARelationalValueHelpers EANativeTermAlgebra.
Unset Implicit Arguments.

Section Addition.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem ent_zero_add rho a : ent_equal M A rho (add zero a) a.
Proof.
  assert (H : forall tau, er_formula_denote M tau (Eq (add zero (Var 0)) (Var 0))).
  { apply (ent_bounded_induction M classic HM); [reflexivity| |].
    - intro tau. apply ent_add_zero, HM.
    - intros tau IH. change (ent_equal M A tau (add zero (Var 0)) (Var 0)) in IH.
      change (ent_equal M A tau (add zero (succ (Var 0))) (succ (Var 0))).
      setoid_rewrite (ent_add_successor M HM tau). now apply ent_successor_proper. }
  exact (ent_valid_instance2 M A _ H rho a zero).
Qed.

Theorem ent_successor_add rho a b :
  ent_equal M A rho (add (succ a) b) (succ (add a b)).
Proof.
  assert (H : forall tau, er_formula_denote M tau
    (Eq (add (succ (Var 1)) (Var 0)) (succ (add (Var 1) (Var 0))))).
  { apply (ent_bounded_induction M classic HM); [reflexivity| |].
    - intro tau. change (ent_equal M A tau
        (add (succ (Var 0)) zero) (succ (add (Var 0) zero))).
      setoid_rewrite (ent_add_zero M HM tau). reflexivity.
    - intros tau IH. change (ent_equal M A tau
        (add (succ (Var 1)) (Var 0)) (succ (add (Var 1) (Var 0)))) in IH.
      change (ent_equal M A tau (add (succ (Var 1)) (succ (Var 0)))
        (succ (add (Var 1) (succ (Var 0))))).
      setoid_rewrite (ent_add_successor M HM tau). now apply ent_successor_proper. }
  exact (ent_valid_instance2 M A _ H rho b a).
Qed.

Theorem ent_add_commutative rho a b : ent_equal M A rho (add a b) (add b a).
Proof.
  assert (H : forall tau, er_formula_denote M tau (Eq (add (Var 1) (Var 0)) (add (Var 0) (Var 1)))).
  { apply (ent_bounded_induction M classic HM); [reflexivity| |].
    - intro tau. change (ent_equal M A tau (add (Var 0) zero) (add zero (Var 0))).
      setoid_rewrite (ent_add_zero M HM tau). setoid_rewrite (ent_zero_add tau). reflexivity.
    - intros tau IH. change (ent_equal M A tau (add (Var 1) (Var 0)) (add (Var 0) (Var 1))) in IH.
      change (ent_equal M A tau (add (Var 1) (succ (Var 0))) (add (succ (Var 0)) (Var 1))).
      setoid_rewrite (ent_add_successor M HM tau). setoid_rewrite (ent_successor_add tau).
      now apply ent_successor_proper. }
  exact (ent_valid_instance2 M A _ H rho b a).
Qed.

Theorem ent_add_associative rho a b c :
  ent_equal M A rho (add (add a b) c) (add a (add b c)).
Proof.
  assert (H : forall tau, er_formula_denote M tau
    (Eq (add (add (Var 1) (Var 2)) (Var 0)) (add (Var 1) (add (Var 2) (Var 0))))).
  { apply (ent_bounded_induction M classic HM); [reflexivity| |].
    - intro tau. change (ent_equal M A tau
        (add (add (Var 0) (Var 1)) zero) (add (Var 0) (add (Var 1) zero))).
      setoid_rewrite (ent_add_zero M HM tau). reflexivity.
    - intros tau IH. change (ent_equal M A tau
        (add (add (Var 1) (Var 2)) (Var 0)) (add (Var 1) (add (Var 2) (Var 0)))) in IH.
      change (ent_equal M A tau (add (add (Var 1) (Var 2)) (succ (Var 0)))
        (add (Var 1) (add (Var 2) (succ (Var 0))))).
      setoid_rewrite (ent_add_successor M HM tau).
      setoid_rewrite (ent_add_successor M HM tau). now apply ent_successor_proper. }
  exact (ent_valid_instance3 M A _ H rho c a b).
Qed.

Theorem ean_add_commutative a b c : er_addition M a b c -> er_addition M b a c.
Proof.
  intro H. pose (rho := fun n => match n with 0 => a | _ => b end).
  pose proof (ent_add_commutative rho (Var 0) (Var 1)) as E.
  apply (proj1 (erv_binary_variables M A rho 0 1 0 c)).
  apply (proj1 (er_equal_term_evaluations M A rho _ _ E c)).
  apply (proj2 (erv_binary_variables M A rho 0 0 1 c)). exact H.
Qed.

Theorem ean_add_associative a b c ab out :
  er_addition M a b ab -> er_addition M ab c out ->
  exists bc, er_addition M b c bc /\ er_addition M a bc out.
Proof.
  intros Hab Hout. pose (rho := erv_values M a b c c).
  pose proof (ent_add_associative rho (Var 0) (Var 1) (Var 2)) as E.
  assert (Hleft : er_term_denote M rho (add (add (Var 0) (Var 1)) (Var 2)) out).
  { exact (er_fn2_eval M rho 0 (add (Var 0) (Var 1)) (Var 2) ab c out
      (er_fn2_eval M rho 0 (Var 0) (Var 1) a b ab
        (er_var_eval M A rho 0) (er_var_eval M A rho 1) Hab)
      (er_var_eval M A rho 2) Hout). }
  pose proof (proj1 (er_equal_term_evaluations M A rho _ _ E out) Hleft) as Hright.
  apply (proj1 (erv_binary_left M A rho 0 (Var 0) (add (Var 1) (Var 2)) a out
    (er_var_eval M A rho 0))) in Hright.
  destruct Hright as [bc [Hbc H]]. exists bc. split; [|exact H].
  exact (proj1 (erv_binary_variables M A rho 0 1 2 bc) Hbc).
Qed.

End Addition.

Print Assumptions ent_zero_add.
Print Assumptions ent_add_commutative.
Print Assumptions ent_add_associative.
Print Assumptions ean_add_commutative.
Print Assumptions ean_add_associative.
