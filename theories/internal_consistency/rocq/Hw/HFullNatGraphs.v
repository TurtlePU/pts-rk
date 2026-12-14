(** Exact full-NAT addition, multiplication and exponentiation graph syntax.
    The generated formulas preserve every original binder and the five
    top-rank lifts, including the encoded h_rec_at substitutions. *)
From Stdlib Require Import Bool.Bool Lists.List.
From Hw Require Import Syntax Theories HOrdinalGraphs HSetSemantics HSetoidSemantics
  HSetoidFacts HSetoidScopedSemantics.
From Hw.generated Require Export HFullNatGraphSyntax.
Import ListNotations.
Unset Implicit Arguments.

Definition h_full_nat_one_formula a := h_instance h_full_nat_one_template [a].
Definition h_full_nat_add_formula a b c := h_instance h_full_nat_add_template [a; b; c].
Definition h_full_nat_mul_formula a b c := h_instance h_full_nat_mul_template [a; b; c].
Definition h_full_nat_exp_formula b c := h_instance h_full_nat_exp_template [b; c].

Definition hfg_one M a := hs_template_denote M [a] h_full_nat_one_template.
Definition hfg_add M a b c := hs_template_denote M [a; b; c] h_full_nat_add_template.
Definition hfg_mul M a b c := hs_template_denote M [a; b; c] h_full_nat_mul_template.
Definition hfg_exp M b c := hs_template_denote M [b; c] h_full_nat_exp_template.

Theorem hfg_one_formula_denote M rho a :
  hs_formula_denote M rho (h_full_nat_one_formula a) <-> hfg_one M (hs_term_denote M rho a).
Proof. apply hs_instance_slots_denote, h_full_nat_one_template_scoped. Qed.
Theorem hfg_add_formula_denote M rho a b c :
  hs_formula_denote M rho (h_full_nat_add_formula a b c) <->
  hfg_add M (hs_term_denote M rho a) (hs_term_denote M rho b) (hs_term_denote M rho c).
Proof. apply hs_instance_slots_denote, h_full_nat_add_template_scoped. Qed.
Theorem hfg_mul_formula_denote M rho a b c :
  hs_formula_denote M rho (h_full_nat_mul_formula a b c) <->
  hfg_mul M (hs_term_denote M rho a) (hs_term_denote M rho b) (hs_term_denote M rho c).
Proof. apply hs_instance_slots_denote, h_full_nat_mul_template_scoped. Qed.
Theorem hfg_exp_formula_denote M rho b c :
  hs_formula_denote M rho (h_full_nat_exp_formula b c) <->
  hfg_exp M (hs_term_denote M rho b) (hs_term_denote M rho c).
Proof. apply hs_instance_slots_denote, h_full_nat_exp_template_scoped. Qed.

Theorem hfg_one_adequate M (classic : h_classical) a :
  hfg_one M a <-> exists z, hss_empty M z /\ hss_successor M z a.
Proof.
  change (hs_formula_denote M (hs_slots M [a])
    (Ex (And (empty (Var 0)) (successor (Var 0) (Var 1)))) <->
      exists z, hss_empty M z /\ hss_successor M z a).
  rewrite (hss_denote_ex M classic). setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite hss_empty_denote. setoid_rewrite (hss_successor_denote M classic).
  cbn [hs_term_denote hs_extend hs_slots nth]. reflexivity.
Qed.

Print Assumptions hfg_add_formula_denote.
Print Assumptions hfg_mul_formula_denote.
Print Assumptions hfg_exp_formula_denote.
Print Assumptions hfg_one_adequate.
