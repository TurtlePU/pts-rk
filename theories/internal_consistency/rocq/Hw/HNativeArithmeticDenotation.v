(** Native window semantics for the exact original bounded arithmetic syntax. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Theories RelationalInterpretation HInterpretation
  HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts HSetoidScopedSemantics
  HFullNatGraphs HNativeFullNatSyntax HNativeBoundedGraphs HNativeIteration
  HNativeAddition HNativeAdditionSyntax HNativeArithmeticSyntax HNativeArithmeticWindows.
Import ListNotations.
Unset Implicit Arguments.

Theorem hnas_mul_spec_denote M (classic : h_classical) (HM : hs_model M) rho d h f :
  hs_formula_denote M rho (hns_mul_spec_formula d h f) <->
    hnw_mul_spec M (hs_term_denote M rho d) (hs_term_denote M rho h) (hs_term_denote M rho f).
Proof.
  unfold hns_mul_spec_formula, hnw_mul_spec.
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hna_spec_formula_denote; assumption. }
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hnb_no_junk_formula_denote. exact classic. }
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hna_functional_formula_denote. exact classic. }
  apply hnas_mul_rec_instance_denote; assumption.
Qed.
Theorem hnas_exp_spec_denote M (classic : h_classical) (HM : hs_model M) rho d h f :
  hs_formula_denote M rho (hns_exp_spec_formula d h f) <->
    hnw_exp_spec M (hs_term_denote M rho d) (hs_term_denote M rho h) (hs_term_denote M rho f).
Proof.
  unfold hns_exp_spec_formula, hnw_exp_spec.
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hna_spec_formula_denote; assumption. }
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hnb_no_junk_formula_denote. exact classic. }
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hna_functional_formula_denote. exact classic. }
  apply hnas_exp_rec_instance_denote; assumption.
Qed.

Theorem hnas_mul_interior_denote M (classic : h_classical) (HM : hs_model M) rho :
  hs_formula_denote M rho hns_mul_interior_template <->
    hnw_mul_interior M (rho 0) (rho 1) (rho 2).
Proof.
  unfold hns_mul_interior_template, hnw_mul_interior, hnw_mul_window.
  rewrite (hss_denote_ex M classic). apply hns_ex_iff. intro d.
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hss_ordinal_instance_denote. exact classic. }
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hss_rank_margin_instance_denote. exact classic. }
  rewrite (hss_denote_ex M classic). apply hns_ex_iff. intro h.
  rewrite (hss_denote_ex M classic). apply hns_ex_iff. intro f.
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hnas_mul_spec_denote; assumption. }
  apply hnb_relation_formula_denote. exact classic.
Qed.
Theorem hnas_exp_interior_denote M (classic : h_classical) (HM : hs_model M) rho :
  hs_formula_denote M rho hns_exp_interior_template <->
    hnw_exp_interior M (rho 0) (rho 1).
Proof.
  unfold hns_exp_interior_template, hnw_exp_interior, hnw_exp_window.
  rewrite (hss_denote_ex M classic). apply hns_ex_iff. intro d.
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hss_ordinal_instance_denote. exact classic. }
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hss_rank_margin_instance_denote. exact classic. }
  rewrite (hss_denote_ex M classic). apply hns_ex_iff. intro h.
  rewrite (hss_denote_ex M classic). apply hns_ex_iff. intro f.
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hnas_exp_spec_denote; assumption. }
  apply hnb_relation_formula_denote. exact classic.
Qed.

Theorem hnas_mul_seed_denote M (classic : h_classical) (HM : hs_model M) rho :
  hs_formula_denote M rho hns_mul_seed_template <->
    hss_nat M (rho 0) /\ hss_nat M (rho 1) /\ hss_nat M (rho 2) /\
    ((hss_empty M (rho 2) /\ (hss_empty M (rho 0) \/ hss_empty M (rho 1))) \/
      hnw_mul_interior M (rho 0) (rho 1) (rho 2)).
Proof.
  unfold hns_mul_seed_template.
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hns_nat_denote. exact classic. }
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hns_nat_denote. exact classic. }
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hns_nat_denote. exact classic. }
  rewrite (hss_denote_or M classic). apply hns_or_iff.
  - rewrite (hss_denote_and M classic). apply hns_and_iff.
    + apply hss_empty_denote.
    + rewrite (hss_denote_or M classic). apply hns_or_iff; apply hss_empty_denote.
  - apply hnas_mul_interior_denote; assumption.
Qed.

Print Assumptions hnas_mul_spec_denote.
Print Assumptions hnas_exp_spec_denote.
Print Assumptions hnas_mul_interior_denote.
Print Assumptions hnas_exp_interior_denote.
