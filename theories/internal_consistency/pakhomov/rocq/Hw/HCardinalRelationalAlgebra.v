(** The actual cardinal representative structure satisfies the complete
    choice-free relational algebra interface. All H-derived suppliers are
    instantiated by their checked proofs. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories HSetSemantics HSetoidSemantics
  HSetoidFacts HSetoidRankCore HSetoidFiniteRank HSetoidCardinalSets
  HSetoidCardinalRelations HSetoidCardinalEquivalence HSetoidFiniteSets
  HSetoidCardinalOperations HSetoidCardinalBijections HSetoidCardinalAlgebra
  HSetoidCardinalOrder HNativeLaws
  EARelationalSemantics EARelationalModelLaws HCardinalTermEvaluation.
Unset Implicit Arguments.

Theorem hce_cardinal_algebra M (classic : h_classical) (HM : hs_model M)
    tag0 tag1 anchor (Hanchor : hss_rank_core M anchor) :
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> ~ hs_equality M tag0 tag1 ->
  er_algebra (hce_cardinal_structure M tag0 tag1 anchor Hanchor).
Proof.
  intros Ht0 Ht1 Hneq.
  pose (rank_laws := (hn_rank_core_laws classic)).
  pose (trichotomy := (hn_ordinal_trichotomy_laws classic)).
  constructor.
  - intros [x Hx].
    exact (hcs_equinumerous_reflexive M classic rank_laws trichotomy HM x Hx).
  - intros [x Hx] [y Hy] Hxy.
    exact (hcs_equinumerous_symmetric M classic rank_laws trichotomy HM x y Hx Hy Hxy).
  - intros [x Hx] [y Hy] [z Hz] Hxy Hyz.
    exact (hcs_equinumerous_transitive M classic rank_laws trichotomy HM x y z Hx Hz Hxy Hyz).
  - destruct (hcs_empty_core_exists M classic HM anchor Hanchor) as [z [Hz Hz0]].
    exists (exist _ z Hz). exact Hz0.
  - intros [x Hx] [y Hy] Hx0 Hy0.
    apply (hcs_equinumerous_of_equal M classic rank_laws trichotomy HM x y Hx).
    apply (proj2 (hs_model_extensionality M classic HM x y)).
    intro z. split; intro Hz; exfalso; [exact (Hx0 z Hz)|exact (Hy0 z Hz)].
  - intros [x Hx] [y Hy] Hxy.
    exact (hcs_equinumerous_empty M x y Hxy).
  - intros f [x Hx]. destruct f.
    + destruct (hcs_successor_total M classic rank_laws trichotomy HM x Hx) as [y [Hy Hxy]].
      exists (exist _ y Hy). exact Hxy.
    + destruct (hcs_exponent_total M classic rank_laws trichotomy HM x Hx) as [y [Hy Hxy]].
      exists (exist _ y Hy). exact Hxy.
  - intros f [x Hx] [y Hy] [z Hz]. destruct f.
    + exact (hcs_successor_functional M classic rank_laws trichotomy HM x y z Hx Hy Hz).
    + exact (hcs_exponent_functional M classic rank_laws trichotomy HM x y z Hx Hy Hz).
  - intros f [x Hx] [x' Hx'] [y Hy] [y' Hy'] Ex Ey. destruct f.
    + exact (hcs_successor_proper M classic rank_laws trichotomy (hn_regularity_laws classic) HM
        x x' y y' Hx Hx' Hy Hy' Ex Ey).
    + exact (hcs_exponent_proper M classic rank_laws trichotomy HM x x' y y' Hx Hx' Hy Hy' Ex Ey).
  - intros f [x Hx] [y Hy]. destruct f.
    + destruct (hcs_addition_total M classic rank_laws trichotomy HM tag0 tag1 x y Ht0 Ht1 Hx Hy)
        as [z [Hz Hxyz]]. exists (exist _ z Hz). exact Hxyz.
    + destruct (hcs_multiplication_total M classic rank_laws trichotomy HM x y Hx Hy)
        as [z [Hz Hxyz]]. exists (exist _ z Hz). exact Hxyz.
  - intros f [x Hx] [y Hy] [z Hz] [w Hw]. destruct f.
    + exact (hcs_addition_functional M classic rank_laws trichotomy HM tag0 tag1 x y z w
        Ht0 Ht1 Hx Hy Hz Hw).
    + exact (hcs_multiplication_functional M classic rank_laws trichotomy HM x y z w Hx Hy Hz Hw).
  - intros f [x Hx] [x' Hx'] [y Hy] [y' Hy'] [z Hz] [z' Hz'] Ex Ey Ez. destruct f.
    + exact (hcs_addition_proper M classic rank_laws trichotomy HM tag0 tag1 x x' y y' z z'
        Ht0 Ht1 Hneq Hx Hx' Hy Hy' Hz Hz' Ex Ey Ez).
    + exact (hcs_multiplication_proper M classic rank_laws trichotomy HM x x' y y' z z'
        Hx Hx' Hy Hy' Hz Hz' Ex Ey Ez).
  - intros [x Hx] [x' Hx'] [y Hy] [y' Hy'] Ex Ey.
    exact (hcs_order_proper M classic HM x x' y y' Hx Hx' Hy Hy' Ex Ey).
Qed.

(** These four fields are already the exact value-level EA laws. The six
    remaining arithmetic recurrence fields are assembled separately. *)
Theorem hce_cardinal_successor_nonzero M (classic : h_classical) (HM : hs_model M)
    tag0 tag1 anchor (Hanchor : hss_rank_core M anchor) :
  forall x sx z, er_successor (hce_cardinal_structure M tag0 tag1 anchor Hanchor) x sx ->
    er_zero (hce_cardinal_structure M tag0 tag1 anchor Hanchor) z ->
    ~ er_equality (hce_cardinal_structure M tag0 tag1 anchor Hanchor) sx z.
Proof.
  intros [x Hx] [sx Hsx] [z Hz].
  exact (hcs_successor_cardinal_nonzero M HM x sx z).
Qed.

Theorem hce_cardinal_successor_injective M (classic : h_classical) (HM : hs_model M)
    tag0 tag1 anchor (Hanchor : hss_rank_core M anchor) :
  forall x y sx sy,
    er_successor (hce_cardinal_structure M tag0 tag1 anchor Hanchor) x sx ->
    er_successor (hce_cardinal_structure M tag0 tag1 anchor Hanchor) y sy ->
    er_equality (hce_cardinal_structure M tag0 tag1 anchor Hanchor) sx sy ->
    er_equality (hce_cardinal_structure M tag0 tag1 anchor Hanchor) x y.
Proof.
  intros [x Hx] [y Hy] [sx Hsx] [sy Hsy].
  exact (hcs_successor_injective M classic HM x y sx sy Hx Hy Hsx Hsy).
Qed.

Theorem hce_cardinal_order_zero M (classic : h_classical) (HM : hs_model M)
    tag0 tag1 anchor (Hanchor : hss_rank_core M anchor) :
  forall x z, er_zero (hce_cardinal_structure M tag0 tag1 anchor Hanchor) z ->
    (er_order (hce_cardinal_structure M tag0 tag1 anchor Hanchor) x z <->
      er_equality (hce_cardinal_structure M tag0 tag1 anchor Hanchor) x z).
Proof.
  intros [x Hx] [z Hz]. exact (hcs_order_zero M classic HM x z Hx).
Qed.

Theorem hce_cardinal_order_successor M (classic : h_classical) (HM : hs_model M)
    tag0 tag1 anchor (Hanchor : hss_rank_core M anchor) :
  forall x y sy, er_successor (hce_cardinal_structure M tag0 tag1 anchor Hanchor) y sy ->
    (er_order (hce_cardinal_structure M tag0 tag1 anchor Hanchor) x sy <->
      er_order (hce_cardinal_structure M tag0 tag1 anchor Hanchor) x y \/
      er_equality (hce_cardinal_structure M tag0 tag1 anchor Hanchor) x sy).
Proof.
  intros [x Hx] [y Hy] [sy Hsy]. exact (hcs_order_successor M classic HM x y sy Hx Hy Hsy).
Qed.

Print Assumptions hce_cardinal_algebra.
Print Assumptions hce_cardinal_successor_nonzero.
Print Assumptions hce_cardinal_successor_injective.
Print Assumptions hce_cardinal_order_zero.
Print Assumptions hce_cardinal_order_successor.
