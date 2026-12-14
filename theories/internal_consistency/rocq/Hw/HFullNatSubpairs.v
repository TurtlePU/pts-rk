(** Exact coordinatewise subpair existence and coverage for full-NAT sums. *)
From Hw Require Import HSetSemantics HSetoidSemantics HSetoidFacts HSetoidCardinalSets
  HNativeLaws HStandardNumerals HFullNatGraphs HFullNatGraphLaws
  HFullNatAdditionAlgebra HFullNatAdditionDomain HSumTransfer.
Unset Implicit Arguments.
Local Opaque hfg_add hs_formula_denote.

Theorem hfs_subpair_exists M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) a b c u v :
  hfg_add M a b c -> hst_le M u a -> hst_le M v b ->
  exists w, hst_le M w c /\ hfg_add M u v w.
Proof.
  intros Habc Hua Hvb.
  destruct (hfd_add_left_decreasing M classic HM cert a b c u Habc Hua) as [q [Hqc Huq]].
  destruct (hfd_add_right_decreasing M classic HM cert u b q v Huq Hvb) as [w [Hwq Huvw]].
  exists w. split; [|exact Huvw].
  exact (hfd_le_trans M classic HM w q c
    (proj2 (proj2 (hfg_add_naturals M classic HM a b c Habc))) Hwq Hqc).
Qed.

Theorem hfs_subpair_coverage M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) a b c w :
  hfg_add M a b c -> hst_le M w c ->
  exists u v, hst_le M u a /\ hst_le M v b /\ hfg_add M u v w.
Proof.
  intros Habc Hwc.
  destruct (hfg_add_naturals M classic HM a b c Habc) as [Ha [Hb Hc]].
  pose proof (hfd_nat_below M classic HM w c Hc Hwc) as Hw.
  assert (Hsmall : hfa_le M w a ->
    exists u v, hst_le M u a /\ hst_le M v b /\ hfg_add M u v w).
  { intro Hwa. destruct (hsn_empty_exists M classic HM) as [z Hz].
    exists w, z. split; [exact Hwa|]. split.
    - exact (hfd_zero_le M classic HM z b Hz Hb).
    - apply (proj2 (hfg_add_zero M classic cert HM w z w Hw Hz)). apply hs_model_reflexive, HM. }
  destruct (hss_ordinal_trichotomy M classic (hn_ordinal_trichotomy_laws classic) HM w a
    (proj1 Hw) (proj1 Ha)) as [Hwa|[Ewa|Haw]].
  - apply Hsmall. now left.
  - apply Hsmall. now right.
  - destruct (hfd_add_interval M classic HM cert a w Ha Hw (or_introl Haw)) as [v Havw].
    exists a, v. split; [exact (hfd_le_refl M HM a)|]. split; [|exact Havw].
    exact (proj2 (hfd_add_right_order M classic HM cert a v w b c Havw Habc) Hwc).
Qed.

Theorem hfs_subpair_laws M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) : hst_subpair_laws M.
Proof.
  constructor.
  - exact (hfs_subpair_exists M classic HM cert).
  - exact (hfs_subpair_coverage M classic HM cert).
Qed.

Print Assumptions hfs_subpair_exists.
Print Assumptions hfs_subpair_coverage.
Print Assumptions hfs_subpair_laws.
