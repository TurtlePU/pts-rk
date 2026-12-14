(** Exponentiation and its ordinary index bound in the original EA model. *)
From Hw Require Import Syntax Hilbert Theories EARelationalSemantics
  EARelationalModelLaws EARelationalRecurrences EARelationalValueHelpers SumArithmeticLaws.
From Hw Require Import EANativeExponent.
Unset Implicit Arguments.

Theorem eas_exp_zero M (A : er_algebra M) (B : er_base_laws M) b c :
  er_zero M b ->
  (er_exponent M b c <-> exists z, er_zero M z /\ er_successor M z c).
Proof.
  intro Hb. rewrite (er_exp_zero_iff M A B b c Hb). split.
  - intro H. now exists b.
  - intros [z [Hz Hs]].
    apply (proj1 (er_unary_proper M A 0 z b c c
      (er_zero_unique M A z b Hz Hb) (er_eq_refl M A c))), Hs.
Qed.

Theorem eas_exp_successor M (A : er_algebra M) (B : er_base_laws M) n b c :
  er_successor M n b ->
  (er_exponent M b c <-> exists r, er_exponent M n r /\ er_addition M r r c).
Proof.
  intro Hs. split.
  - intro H. destruct (er_unary_total M A 1 n) as [r Hr]. exists r. split; [exact Hr|].
    exact (proj1 (er_exp_successor_iff M A B n b r c Hs Hr) H).
  - intros [r [Hr H]]. exact (proj2 (er_exp_successor_iff M A B n b r c Hs Hr) H).
Qed.

Theorem eas_exp_index_successor M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) n b r : er_successor M n b -> er_exponent M n r -> er_order M b r.
Proof.
  intros Hs He. pose (A := er_model_algebra M HM). pose (rho := fun _ : nat => n).
  pose proof (ent_exp_index_successor M classic HM rho (Var 0)) as H.
  change (er_formula_denote M rho (le (succ (Var 0)) (exp2 (Var 0)))) in H.
  exact (proj1 (er_le_values M A rho _ _ b r
    (er_fn1_eval M rho 0 (Var 0) n b (er_var_eval M A rho 0) Hs)
    (er_fn1_eval M rho 1 (Var 0) n r (er_var_eval M A rho 0) He)) H).
Qed.

Theorem ea_sum_exp_laws M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) (B : er_base_laws M) : sum_exp_laws M.
Proof.
  constructor.
  - exact (eas_exp_zero M (er_model_algebra M HM) B).
  - exact (eas_exp_successor M (er_model_algebra M HM) B).
  - exact (eas_exp_index_successor M classic HM).
Qed.

Print Assumptions eas_exp_index_successor.
Print Assumptions ea_sum_exp_laws.
