(** The core-cardinal structure satisfies all ten unchanged EA base axioms.
    Every set-theoretic supplier is an actual checked theorem of H. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Theories HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidRankCore HSetoidCardinalSets HSetoidFiniteSets HSetoidCardinalOperations
  HSetoidCardinalSum HSetoidCardinalProductRecurrence HSetoidCardinalPowerRecurrence
  HNativeLaws EARelationalSemantics EARelationalModelLaws
  HCardinalTermEvaluation HCardinalRelationalAlgebra.
Unset Implicit Arguments.

Theorem hce_cardinal_base_laws M (classic : h_classical) (HM : hs_model M)
    tag0 tag1 anchor (Hanchor : hss_rank_core M anchor) :
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> ~ hs_equality M tag0 tag1 ->
  er_base_laws (hce_cardinal_structure M tag0 tag1 anchor Hanchor).
Proof.
  intros Ht0 Ht1 Hneq. constructor.
  - exact (hce_cardinal_successor_nonzero M classic HM tag0 tag1 anchor Hanchor).
  - exact (hce_cardinal_successor_injective M classic HM tag0 tag1 anchor Hanchor).
  - intros [x Hx] [z Hz] [r Hr].
    exact (hcs_add_zero M classic HM tag0 tag1 x z r Ht0 Ht1 Hx Hz Hr).
  - intros [x Hx] [y Hy] [sy Hsy] [xy Hxy] [lhs Hlhs] [rhs Hrhs].
    exact (hcs_add_successor M classic HM tag0 tag1 x y sy xy lhs rhs
      Ht0 Ht1 Hneq Hx Hy Hsy Hxy Hlhs Hrhs).
  - intros [x Hx] [z Hz] [r Hr]. exact (hcs_mul_zero M classic HM x z r Hx Hz Hr).
  - intros [x Hx] [y Hy] [sy Hsy] [xy Hxy] [lhs Hlhs] [rhs Hrhs].
    exact (hcs_mul_successor M classic HM tag0 tag1 x y sy xy lhs rhs
      Ht0 Ht1 Hneq Hx Hy Hsy Hxy Hlhs Hrhs).
  - intros [z Hz] [one Hone] [e He]. exact (hcs_exp_zero M classic HM z one e Hz Hone He).
  - intros [x Hx] [sx Hsx] [ex Hex] [esx Hesx] [sum Hsum].
    exact (hcs_exp_successor M classic HM tag0 tag1 x sx ex esx sum
      Ht0 Ht1 Hneq Hx Hsx Hex Hesx Hsum).
  - exact (hce_cardinal_order_zero M classic HM tag0 tag1 anchor Hanchor).
  - exact (hce_cardinal_order_successor M classic HM tag0 tag1 anchor Hanchor).
Qed.

Theorem hce_cardinal_base_axioms M (classic : h_classical) (HM : hs_model M)
    tag0 tag1 anchor (Hanchor : hss_rank_core M anchor) :
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> ~ hs_equality M tag0 tag1 ->
  forall index p, ea_base_formula index (Var 0) (Var 1) = Some p ->
    forall rho, er_formula_denote (hce_cardinal_structure M tag0 tag1 anchor Hanchor) rho p.
Proof.
  intros Ht0 Ht1 Hneq. apply (er_base_laws_sound _ classic).
  - exact (hce_cardinal_algebra M classic HM tag0 tag1 anchor Hanchor Ht0 Ht1 Hneq).
  - exact (hce_cardinal_base_laws M classic HM tag0 tag1 anchor Hanchor Ht0 Ht1 Hneq).
Qed.

Theorem hce_cardinal_tags_exist M (classic : h_classical) : hs_model M -> forall anchor,
  hss_rank_core M anchor -> exists tag0 tag1,
    hss_rank_core M tag0 /\ hss_rank_core M tag1 /\ ~ hs_equality M tag0 tag1.
Proof.
  intros HM anchor Hanchor.
  destruct (hcs_empty_core_exists M classic HM anchor Hanchor) as [e [He Hempty]].
  destruct (hcs_pair_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM e e He He)
    as [s [Hs Hsingle]]. exists e,s. split; [exact He|]. split; [exact Hs|]. intro Ees.
  apply (Hempty e). apply (proj2 (hs_model_membership_congruent M classic HM e e e s
    (hs_model_reflexive M HM e) Ees)). exact (hcs_pair_left M HM e e s Hsingle).
Qed.

Print Assumptions hce_cardinal_base_laws.
Print Assumptions hce_cardinal_base_axioms.
Print Assumptions hce_cardinal_tags_exist.
