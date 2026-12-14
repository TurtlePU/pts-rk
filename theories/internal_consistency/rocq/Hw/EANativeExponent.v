(** The elementary exponentiation index bound needs only its original
    recurrence and the native ordered-addition laws. *)
From Stdlib Require Import Setoid Morphisms.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeTermAlgebra EANativeTermOrder EANativeOrder EANativeAddition
  EANativeAdditionOrder EANativeMultiplication.
Unset Implicit Arguments.

Section Exponent.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ent_zero_le rho a : ent_order M A rho zero a.
Proof.
  destruct (er_zero_total M A) as [z Hz], (er_term_total M A rho a) as [x Hx].
  exact (proj2 (er_le_values M A rho zero a z x Hz Hx) (ean_zero_le M classic HM z x Hz)).
Qed.

Theorem ent_exp_index_successor rho a : ent_order M A rho (succ a) (exp2 a).
Proof.
  assert (H : forall tau, er_formula_denote M tau (le (succ (Var 0)) (exp2 (Var 0)))).
  { apply (ent_bounded_induction M classic HM); [reflexivity| |].
    - intro tau. change (ent_order M A tau one (exp2 zero)).
      setoid_rewrite (ent_exp_zero M HM tau). apply ent_order_reflexive; assumption.
    - intros tau IH. change (ent_order M A tau (succ (Var 0)) (exp2 (Var 0))) in IH.
      change (ent_order M A tau (succ (succ (Var 0))) (exp2 (succ (Var 0)))).
      setoid_rewrite (ent_exp_successor M HM tau).
      assert (Hone : ent_order M A tau one (exp2 (Var 0))).
      { apply (ent_order_transitive M classic HM tau one (succ (Var 0)) (exp2 (Var 0))); [|exact IH].
        apply (proj2 (ent_successor_order M classic HM tau zero (Var 0))), ent_zero_le. }
      assert (E : ent_equal M A tau (succ (succ (Var 0))) (add (succ (Var 0)) one)).
      { unfold one. setoid_rewrite (ent_add_successor M HM tau).
        setoid_rewrite (ent_add_zero M HM tau). reflexivity. }
      setoid_rewrite E. apply (ent_add_monotone M classic HM); assumption. }
  exact (ent_valid_instance2 M A _ H rho a zero).
Qed.

End Exponent.

Print Assumptions ent_exp_index_successor.
