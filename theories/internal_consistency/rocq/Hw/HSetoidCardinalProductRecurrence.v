(** The exact multiplication zero and successor laws for core cardinals. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidRankCore HSetoidFiniteRank HSetoidCardinalSets HSetoidCardinalRelations
  HSetoidCardinalEquivalence HSetoidFiniteSets HSetoidFinitePowerset
  HSetoidCardinalOperations HSetoidCardinalBijections HSetoidCardinalCoproduct
  HSetoidCardinalAlgebra HSetoidCardinalSum HNativeLaws.
Unset Implicit Arguments.

Theorem hcs_mul_zero M (classic : h_classical) : hs_model M -> forall a z r,
  hss_rank_core M a -> hss_rank_core M z -> hss_rank_core M r -> hss_empty M z ->
  hcs_multiplication M a z r -> hcs_equinumerous M r z.
Proof.
  intros HM a z r Ha Hz Hr Hempty [p [Hp Epr]].
  assert (Hpempty : hss_empty M p).
  { intros t Ht. destruct (proj1 (Hp t) Ht) as [x [Hx [y [Hy Hop]]]]. exact (Hempty y Hy). }
  pose proof (proj1 (hcs_equinumerous_empty M p r Epr) Hpempty) as Hrempty.
  apply (hcs_equinumerous_of_equal M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM r z Hr).
  apply (proj2 (hs_model_extensionality M classic HM r z)). intro t. split; intro Ht;
    exfalso; [exact (Hrempty t Ht)|exact (Hempty t Ht)].
Qed.

Theorem hcs_product_adjoin_union M (classic : h_classical) : hs_model M -> forall a b u bs s p q r,
  hcs_adjoin M b u bs -> hcs_pair M u u s -> hcs_product M a b p ->
  hcs_product M a s q -> hcs_product M a bs r -> hcs_union M p q r.
Proof.
  intros HM a b u bs s p q r Hjoin Hsingle Hp Hq Hr t.
  pose proof (hcs_product_singleton M classic HM a u s q Hsingle Hq t) as Hcopy.
  split.
  - intro Ht. destruct (proj1 (Hr t) Ht) as [x [Hx [y [Hy Hop]]]].
    destruct (proj1 (Hjoin y) Hy) as [Hyb|Eyu].
    + left. apply (proj2 (Hp t)). exists x. split; [exact Hx|]. exists y. auto.
    + right. apply (proj2 Hcopy). exists x. split; [exact Hx|].
      exact (hcs_opair_transport M classic HM x x y u t t
        (hs_model_reflexive M HM x) Eyu (hs_model_reflexive M HM t) Hop).
  - intros [Htp|Htq].
    + destruct (proj1 (Hp t) Htp) as [x [Hx [y [Hy Hop]]]].
      apply (proj2 (Hr t)). exists x. split; [exact Hx|]. exists y. split; [apply (proj2 (Hjoin y)); now left|exact Hop].
    + destruct (proj1 Hcopy Htq) as [x [Hx Hop]].
      apply (proj2 (Hr t)). exists x. split; [exact Hx|]. exists u. split; [|exact Hop].
      apply (proj2 (Hjoin u)). right. now apply hs_model_reflexive.
Qed.

Theorem hcs_product_adjoin_disjoint M (classic : h_classical) : hs_model M -> forall a b u s p q,
  ~ hs_membership M u b -> hcs_pair M u u s -> hcs_product M a b p -> hcs_product M a s q ->
  hcs_disjoint M p q.
Proof.
  intros HM a b u s p q Hfresh Hsingle Hp Hq t Htp Htq.
  destruct (proj1 (Hp t) Htp) as [x [Hx [y [Hy Hop]]]].
  destruct (proj1 (hcs_product_singleton M classic HM a u s q Hsingle Hq t) Htq) as [z [Hz Hzt]].
  pose proof (proj2 (hcs_opair_injective M classic HM x y z u t Hop Hzt)) as Eyu.
  apply Hfresh. apply (proj1 (hs_model_membership_congruent M classic HM y u b b Eyu (hs_model_reflexive M HM b))). exact Hy.
Qed.

Theorem hcs_product_successor M (classic : h_classical) : hs_model M -> forall tag0 tag1 a b bs p q,
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> ~ hs_equality M tag0 tag1 ->
  hss_rank_core M a -> hss_rank_core M b -> hcs_adjoin M b b bs ->
  hcs_product M a b p -> hcs_product M a bs q -> hcs_addition M tag0 tag1 p a q.
Proof.
  intros HM tag0 tag1 a b bs p q Ht0 Ht1 Hneq Ha Hb Hbs Hp Hq.
  pose proof (hcs_adjoin_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM b b bs Hb Hb Hbs) as Hbscore.
  pose proof (hcs_product_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a b p Ha Hb Hp) as Hpcore.
  pose proof (hcs_product_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a bs q Ha Hbscore Hq) as Hqcore.
  destruct (hcs_pair_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM b b Hb Hb) as [s [Hscore Hsingle]].
  destruct (hcs_product_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a s Ha Hscore) as [r [Hrcore Hr]].
  pose proof (hcs_disjoint_union_addition M classic HM tag0 tag1 p r q Ht0 Ht1 Hneq Hpcore Hrcore
    (hcs_product_adjoin_disjoint M classic HM a b b s p r
      (hcs_core_no_self M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) (hn_regularity_laws classic) HM b Hb) Hsingle Hp Hr)
    (hcs_product_adjoin_union M classic HM a b b bs s p r q Hbs Hsingle Hp Hr Hq)) as Hsum.
  exact (hcs_addition_transport M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag0 tag1 p p r a q q
    Ht0 Ht1 Hneq Hpcore Hpcore Hrcore Ha Hqcore Hqcore
    (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM p Hpcore)
    (hcs_tagged_copy_equinumerous M classic HM a b r Ha Hb Hrcore
      (hcs_product_singleton M classic HM a b s r Hsingle Hr))
    (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM q Hqcore) Hsum).
Qed.

Theorem hcs_mul_successor M (classic : h_classical) : hs_model M -> forall tag0 tag1 a b sb ab lhs rhs,
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> ~ hs_equality M tag0 tag1 ->
  hss_rank_core M a -> hss_rank_core M b -> hss_rank_core M sb -> hss_rank_core M ab ->
  hss_rank_core M lhs -> hss_rank_core M rhs ->
  hcs_successor M b sb -> hcs_multiplication M a b ab ->
  hcs_multiplication M a sb lhs -> hcs_addition M tag0 tag1 ab a rhs -> hcs_equinumerous M lhs rhs.
Proof.
  intros HM tag0 tag1 a b sb ab lhs rhs Ht0 Ht1 Hneq Ha Hb Hsb Hab Hlhs Hrhs
    [bs [Hbs Ebs]] [p [Hp Epab]] Hlhsmul Hr.
  pose proof (hcs_adjoin_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM b b bs Hb Hb Hbs) as Hbscore.
  pose proof (hcs_product_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a b p Ha Hb Hp) as Hpcore.
  pose proof (hcs_multiplication_transport M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a a sb bs lhs lhs
    Ha Ha Hsb Hbscore Hlhs Hlhs
    (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a Ha)
    (hcs_equinumerous_symmetric M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM bs sb Hbscore Hsb Ebs)
    (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM lhs Hlhs) Hlhsmul)
    as [q [Hq Eqlhs]].
  pose proof (hcs_product_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a bs q Ha Hbscore Hq) as Hqcore.
  pose proof (hcs_product_successor M classic HM tag0 tag1 a b bs p q Ht0 Ht1 Hneq Ha Hb Hbs Hp Hq) as Hpq.
  pose proof (hcs_addition_transport M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag0 tag1 p ab a a q lhs
    Ht0 Ht1 Hneq Hpcore Hab Ha Ha Hqcore Hlhs Epab
    (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a Ha) Eqlhs Hpq) as Hsum.
  exact (hcs_addition_functional M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag0 tag1 ab a lhs rhs
    Ht0 Ht1 Hab Ha Hlhs Hrhs Hsum Hr).
Qed.

Print Assumptions hcs_mul_zero.
Print Assumptions hcs_product_successor.
Print Assumptions hcs_mul_successor.
