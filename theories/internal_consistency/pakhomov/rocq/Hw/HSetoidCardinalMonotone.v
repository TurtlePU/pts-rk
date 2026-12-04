(** Concrete intermediate-cardinal bounds used to reflect arithmetic graph
    recurrences into the natural-ordinal cut. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Theories HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidRankCore HSetoidFiniteRank HSetoidCardinalSets HSetoidCardinalRelations
  HSetoidCardinalEquivalence HSetoidFiniteSets HSetoidFinitePowerset
  HSetoidCardinalOperations HSetoidCardinalBijections HSetoidCardinalCoproduct
  HSetoidCardinalSum HSetoidCardinalOrder HNativeLaws.
Unset Implicit Arguments.

Theorem hcs_coproduct_left_order M (classic : h_classical) : hs_model M -> forall tag0 tag1 a b p,
  hss_rank_core M tag0 -> hss_rank_core M a -> hcs_coproduct M tag0 tag1 a b p -> hcs_order M a p.
Proof.
  intros HM tag0 tag1 a b p Ht0 Ha Hp.
  destruct (hcs_pair_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag0 tag0 Ht0 Ht0)
    as [s [Hscore Hsingle]].
  destruct (hcs_product_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a s Ha Hscore)
    as [q [Hqcore Hq]]. exists q. split.
  - intros z Hz. apply (proj2 (Hp z)). left.
    exact (proj1 (hcs_product_singleton M classic HM a tag0 s q Hsingle Hq z) Hz).
  - apply (hcs_equinumerous_symmetric M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM q a Hqcore Ha).
    exact (hcs_tagged_copy_equinumerous M classic HM a tag0 q Ha Ht0 Hqcore
      (hcs_product_singleton M classic HM a tag0 s q Hsingle Hq)).
Qed.

Theorem hcs_coproduct_right_order M (classic : h_classical) : hs_model M -> forall tag0 tag1 a b p,
  hss_rank_core M tag1 -> hss_rank_core M b -> hcs_coproduct M tag0 tag1 a b p -> hcs_order M b p.
Proof.
  intros HM tag0 tag1 a b p Ht1 Hb.
  destruct (hcs_pair_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag1 tag1 Ht1 Ht1)
    as [s [Hscore Hsingle]].
  destruct (hcs_product_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM b s Hb Hscore)
    as [q [Hqcore Hq]]. intro Hp. exists q. split.
  - intros z Hz. apply (proj2 (Hp z)). right.
    exact (proj1 (hcs_product_singleton M classic HM b tag1 s q Hsingle Hq z) Hz).
  - apply (hcs_equinumerous_symmetric M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM q b Hqcore Hb).
    exact (hcs_tagged_copy_equinumerous M classic HM b tag1 q Hb Ht1 Hqcore
      (hcs_product_singleton M classic HM b tag1 s q Hsingle Hq)).
Qed.

Theorem hcs_addition_bounds M (classic : h_classical) : hs_model M -> forall tag0 tag1 a b c,
  hss_rank_core M tag0 -> hss_rank_core M tag1 ->
  hss_rank_core M a -> hss_rank_core M b -> hss_rank_core M c ->
  hcs_addition M tag0 tag1 a b c -> hcs_order M a c /\ hcs_order M b c.
Proof.
  intros HM tag0 tag1 a b c Ht0 Ht1 Ha Hb Hc [p [Hp Epc]].
  pose proof (hcs_coproduct_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag0 tag1 a b p Ht0 Ht1 Ha Hb Hp) as Hpcore.
  split.
  - apply (proj1 (hcs_order_proper M classic HM a a p c Ha Ha Hpcore Hc
      (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a Ha) Epc)).
    exact (hcs_coproduct_left_order M classic HM tag0 tag1 a b p Ht0 Ha Hp).
  - apply (proj1 (hcs_order_proper M classic HM b b p c Hb Hb Hpcore Hc
      (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM b Hb) Epc)).
    exact (hcs_coproduct_right_order M classic HM tag0 tag1 a b p Ht1 Hb Hp).
Qed.

Theorem hcs_coproduct_subset_right M tag0 tag1 a b b' p q :
  hss_subset M b b' -> hcs_coproduct M tag0 tag1 a b p -> hcs_coproduct M tag0 tag1 a b' q ->
  hss_subset M p q.
Proof.
  intros Hbb Hp Hq t Ht. apply (proj2 (Hq t)).
  destruct (proj1 (Hp t) Ht) as [Hleft|[x [Hx Hop]]]; [now left|].
  right. exists x. split; [exact (Hbb x Hx)|exact Hop].
Qed.

Theorem hcs_addition_subset_order M (classic : h_classical) : hs_model M -> forall tag0 tag1 a b b' x y,
  hss_rank_core M tag0 -> hss_rank_core M tag1 ->
  hss_rank_core M a -> hss_rank_core M b -> hss_rank_core M b' ->
  hss_rank_core M x -> hss_rank_core M y -> hss_subset M b b' ->
  hcs_addition M tag0 tag1 a b x -> hcs_addition M tag0 tag1 a b' y -> hcs_order M x y.
Proof.
  intros HM tag0 tag1 a b b' x y Ht0 Ht1 Ha Hb Hb' Hx Hy Hbb [p [Hp Epx]] [q [Hq Eqy]].
  pose proof (hcs_coproduct_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag0 tag1 a b p Ht0 Ht1 Ha Hb Hp) as Hpcore.
  pose proof (hcs_coproduct_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag0 tag1 a b' q Ht0 Ht1 Ha Hb' Hq) as Hqcore.
  apply (proj1 (hcs_order_proper M classic HM p x q y Hpcore Hx Hqcore Hy Epx Eqy)).
  exact (hcs_order_subset M classic HM p q Hpcore (hcs_coproduct_subset_right M tag0 tag1 a b b' p q Hbb Hp Hq)).
Qed.

Theorem hcs_product_subset_right M a b b' p q :
  hss_subset M b b' -> hcs_product M a b p -> hcs_product M a b' q -> hss_subset M p q.
Proof.
  intros Hbb Hp Hq t Ht. destruct (proj1 (Hp t) Ht) as [x [Hx [y [Hy Hop]]]].
  apply (proj2 (Hq t)). exists x. split; [exact Hx|]. exists y. split; [exact (Hbb y Hy)|exact Hop].
Qed.

Theorem hcs_multiplication_subset_order M (classic : h_classical) : hs_model M -> forall a b b' x y,
  hss_rank_core M a -> hss_rank_core M b -> hss_rank_core M b' ->
  hss_rank_core M x -> hss_rank_core M y -> hss_subset M b b' ->
  hcs_multiplication M a b x -> hcs_multiplication M a b' y -> hcs_order M x y.
Proof.
  intros HM a b b' x y Ha Hb Hb' Hx Hy Hbb [p [Hp Epx]] [q [Hq Eqy]].
  pose proof (hcs_product_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a b p Ha Hb Hp) as Hpcore.
  pose proof (hcs_product_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a b' q Ha Hb' Hq) as Hqcore.
  apply (proj1 (hcs_order_proper M classic HM p x q y Hpcore Hx Hqcore Hy Epx Eqy)).
  exact (hcs_order_subset M classic HM p q Hpcore (hcs_product_subset_right M a b b' p q Hbb Hp Hq)).
Qed.

Theorem hcs_exponent_subset_order M (classic : h_classical) : hs_model M -> forall a b x y,
  hss_rank_core M a -> hss_rank_core M b -> hss_rank_core M x -> hss_rank_core M y -> hss_subset M a b ->
  hcs_exponent M a x -> hcs_exponent M b y -> hcs_order M x y.
Proof.
  intros HM a b x y Ha Hb Hx Hy Hab [p [Hp Epx]] [q [Hq Eqy]].
  pose proof (hcs_pow_core M classic (hn_rank_core_laws classic) HM a p Ha Hp) as Hpcore.
  pose proof (hcs_pow_core M classic (hn_rank_core_laws classic) HM b q Hb Hq) as Hqcore.
  apply (proj1 (hcs_order_proper M classic HM p x q y Hpcore Hx Hqcore Hy Epx Eqy)).
  apply (hcs_order_subset M classic HM p q Hpcore). intros z Hzp. apply (proj2 (Hq z)).
  exact (hss_subset_trans M z a b (proj1 (Hp z) Hzp) Hab).
Qed.

Print Assumptions hcs_addition_bounds.
Print Assumptions hcs_addition_subset_order.
Print Assumptions hcs_multiplication_subset_order.
Print Assumptions hcs_exponent_subset_order.
