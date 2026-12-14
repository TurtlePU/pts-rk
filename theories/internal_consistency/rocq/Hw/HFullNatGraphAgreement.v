(** The fixed original full-NAT formulas satisfy the arithmetic interface for
    ordinal-cut transfer.  Every H valuation tail is covered by scope. *)
From Stdlib Require Import Lists.List Lia.
From Hw Require Import Syntax HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidScopedSemantics HSetoidRankCore HSetoidCardinalSets HSetoidCardinalOperations
  HFullNatGraphs HFullNatGraphLaws HFullNatCardinalComparison HOrdinalCutTransfer.
Import ListNotations.
Unset Implicit Arguments.

Theorem hfg_add_template_denote M rho :
  hs_formula_denote M rho h_full_nat_add_template <-> hfg_add M (rho 0) (rho 1) (rho 2).
Proof.
  unfold hfg_add, hs_template_denote.
  apply (hs_formula_denote_ext_scoped M 3); [exact h_full_nat_add_template_scoped|].
  intros [|[|[|i]]] Hi; cbn [hs_slots nth]; try reflexivity; lia.
Qed.
Theorem hfg_mul_template_denote M rho :
  hs_formula_denote M rho h_full_nat_mul_template <-> hfg_mul M (rho 0) (rho 1) (rho 2).
Proof.
  unfold hfg_mul, hs_template_denote.
  apply (hs_formula_denote_ext_scoped M 3); [exact h_full_nat_mul_template_scoped|].
  intros [|[|[|i]]] Hi; cbn [hs_slots nth]; try reflexivity; lia.
Qed.
Theorem hfg_exp_template_denote M rho :
  hs_formula_denote M rho h_full_nat_exp_template <-> hfg_exp M (rho 0) (rho 1).
Proof.
  unfold hfg_exp, hs_template_denote.
  apply (hs_formula_denote_ext_scoped M 2); [exact h_full_nat_exp_template_scoped|].
  intros [|[|i]] Hi; cbn [hs_slots nth]; try reflexivity; lia.
Qed.

Theorem hfg_graph_agreement M (classic : h_classical)
  (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws) (exp_cert : hfg_exp_laws)
  (HM : hs_model M) tag0 tag1 :
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> ~ hs_equality M tag0 tag1 ->
  hct_graph_agreement M tag0 tag1 h_full_nat_exp_template h_full_nat_add_template h_full_nat_mul_template.
Proof.
  intros Ht0 Ht1 Hneq. constructor.
  - intros rho H0 H1. rewrite hfg_exp_template_denote.
    exact (hfg_exp_cardinal M classic add_cert exp_cert HM tag0 tag1 (rho 0) (rho 1) Ht0 Ht1 Hneq H0 H1).
  - intros rho H0 H1 H2. rewrite hfg_add_template_denote.
    exact (hfg_add_cardinal M classic add_cert HM tag0 tag1 (rho 0) (rho 1) (rho 2) Ht0 Ht1 Hneq H0 H1 H2).
  - intros rho H0 H1 H2. rewrite hfg_mul_template_denote.
    exact (hfg_mul_cardinal M classic add_cert mul_cert HM tag0 tag1 (rho 0) (rho 1) (rho 2) Ht0 Ht1 Hneq H0 H1 H2).
Qed.

Print Assumptions hfg_add_template_denote.
Print Assumptions hfg_mul_template_denote.
Print Assumptions hfg_exp_template_denote.
Print Assumptions hfg_graph_agreement.
