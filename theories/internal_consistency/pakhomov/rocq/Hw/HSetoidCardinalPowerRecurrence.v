(** The exact exponentiation zero and successor laws. A powerset of a fresh
    one-point extension splits into two disjoint copies of the old powerset. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidRankCore HSetoidFiniteRank HSetoidCardinalSets HSetoidCardinalRelations
  HSetoidCardinalEquivalence HSetoidFiniteSets HSetoidFiniteImages HSetoidFinitePowerset
  HSetoidCardinalOperations HSetoidCardinalBijections HSetoidCardinalCoproduct
  HSetoidCardinalAlgebra HSetoidCardinalSum HNativeLaws.
Unset Implicit Arguments.

Theorem hcs_pow_empty_adjoin M (classic : h_classical) : hs_model M -> forall e p,
  hss_empty M e -> hss_pow M e p -> hcs_adjoin M e e p.
Proof.
  intros HM e p He Hp z. split.
  - intro Hzp. right. apply (proj2 (hs_model_extensionality M classic HM z e)).
    intro w. split; [exact (proj1 (Hp z) Hzp w)|]. intro Hw. exfalso. exact (He w Hw).
  - intros [Hze|Eze]; [exfalso; exact (He z Hze)|].
    apply (proj2 (Hp z)). intros w Hw.
    apply (proj1 (hs_model_membership_congruent M classic HM w w z e (hs_model_reflexive M HM w) Eze)). exact Hw.
Qed.

Theorem hcs_exp_zero M (classic : h_classical) : hs_model M -> forall z one e,
  hss_rank_core M z -> hss_rank_core M one -> hss_rank_core M e -> hss_empty M z ->
  hcs_successor M z one -> hcs_exponent M z e -> hcs_equinumerous M e one.
Proof.
  intros HM z one e Hz Hone He Hempty [s [Hs Esone]] [p [Hp Epe]].
  apply (hcs_cardinal_output_unique M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM p s e one
    (hcs_pow_core M classic (hn_rank_core_laws classic) HM z p Hz Hp) He Hone); [|exact Epe|exact Esone].
  exact (hcs_adjoin_unique M classic HM z z p s (hcs_pow_empty_adjoin M classic HM z p Hempty Hp) Hs).
Qed.

Theorem hcs_fresh_adjoin_image_injective M (classic : h_classical) : hs_model M -> forall a u x y z,
  ~ hs_membership M u a -> hss_subset M x a -> hss_subset M y a ->
  hcs_adjoin M x u z -> hcs_adjoin M y u z -> hs_equality M x y.
Proof.
  intros HM a u x y z Hfresh Hxa Hya Hxz Hyz.
  apply (proj2 (hs_model_extensionality M classic HM x y)). intro v. split.
  - intro Hvx. destruct (proj1 (Hyz v) (proj2 (Hxz v) (or_introl Hvx))) as [Hvy|Evu]; [exact Hvy|].
    exfalso. apply Hfresh.
    apply (proj1 (hs_model_membership_congruent M classic HM v u a a Evu (hs_model_reflexive M HM a))). exact (Hxa v Hvx).
  - intro Hvy. destruct (proj1 (Hxz v) (proj2 (Hyz v) (or_introl Hvy))) as [Hvx|Evu]; [exact Hvx|].
    exfalso. apply Hfresh.
    apply (proj1 (hs_model_membership_congruent M classic HM v u a a Evu (hs_model_reflexive M HM a))). exact (Hya v Hvy).
Qed.

Theorem hcs_function_image_bijection M f a b c :
  hcs_function M f a b -> hcs_image M f a c ->
  (forall x y z, hcs_edge M f x z -> hcs_edge M f y z -> hs_equality M x y) -> hcs_bijection M f a c.
Proof.
  intros Hf Himage Hinj. constructor.
  - constructor.
    + intros t Ht. destruct (hcf_typed M f a b Hf t Ht) as [x [y [Hx [Hy Hop]]]].
      exists x,y. split; [exact Hx|]. split; [|exact Hop].
      apply (proj2 (Himage y)). exists x. split; [exact Hx|]. exists t. auto.
    + intros x Hx. destruct (hcf_total M f a b Hf x Hx) as [y [Hy Hxy]].
      exists y. split; [apply (proj2 (Himage y)); exists x; auto|exact Hxy].
    + exact (hcf_functional M f a b Hf).
  - exact Hinj.
  - intros y Hy. exact (proj1 (Himage y) Hy).
Qed.

Theorem hcs_pow_successor M (classic : h_classical) : hs_model M -> forall tag0 tag1 a sa p q,
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> ~ hs_equality M tag0 tag1 ->
  hss_rank_core M a -> hcs_adjoin M a a sa -> hss_pow M a p -> hss_pow M sa q ->
  hcs_addition M tag0 tag1 p p q.
Proof.
  intros HM tag0 tag1 a sa p q Ht0 Ht1 Hneq Ha Hsa Hp Hq.
  pose proof (hcs_adjoin_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a a sa Ha Ha Hsa) as Hsacore.
  pose proof (hcs_pow_core M classic (hn_rank_core_laws classic) HM a p Ha Hp) as Hpcore.
  pose proof (hcs_pow_core M classic (hn_rank_core_laws classic) HM sa q Hsacore Hq) as Hqcore.
  pose proof (hcs_core_no_self M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) (hn_regularity_laws classic) HM a Ha) as Hfresh.
  destruct (hcs_adjoin_map_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM p a q Hpcore Hqcore)
    as [f [Hfcore Hmap]].
  pose proof (hcs_adjoin_map_edge M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM p a q f Hpcore Hqcore Hmap) as E.
  assert (Hfunc : hcs_function M f p q).
  { apply (hcs_adjoin_map_function M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM p a q f Hpcore Hqcore Hmap).
    intros x Hxp. pose proof (hss_rank_core_transitive M (hn_rank_core_laws classic) HM x p Hpcore Hxp) as Hxcore.
    destruct (hcs_adjoin_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM x a Hxcore Ha)
      as [y [Hycore Hxy]]. exists y. split; [|exact Hxy]. apply (proj2 (Hq y)).
    apply (hcs_adjoin_subset M classic HM x a y sa Hxy).
    - intros v Hv. apply (proj2 (Hsa v)). left. exact (proj1 (Hp x) Hxp v Hv).
    - apply (proj2 (Hsa a)). right. now apply hs_model_reflexive. }
  destruct (hcs_image_core_exists M classic HM f p q p Hqcore Hfunc) as [r [Hrcore Himage]].
  assert (Hbij : hcs_bijection M f p r).
  { apply (hcs_function_image_bijection M f p q r Hfunc Himage).
    intros x y z Hxz Hyz. apply E in Hxz as [Hxp [_ Hxz]]. apply E in Hyz as [Hyp [_ Hyz]].
    exact (hcs_fresh_adjoin_image_injective M classic HM a a x y z Hfresh
      (proj1 (Hp x) Hxp) (proj1 (Hp y) Hyp) Hxz Hyz). }
  assert (Hdisjoint : hcs_disjoint M p r).
  { intros z Hzp Hzr. destruct (proj1 (Himage z) Hzr) as [x [Hxp Hxz]].
    apply E in Hxz as [_ [_ Hxz]]. apply Hfresh. apply (proj1 (Hp z) Hzp a).
    apply (proj2 (Hxz a)). right. now apply hs_model_reflexive. }
  pose proof (hcs_disjoint_union_addition M classic HM tag0 tag1 p r q Ht0 Ht1 Hneq Hpcore Hrcore Hdisjoint
    (hcs_pow_adjoin_union M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a a sa p q f r
      Hqcore Hpcore Hp Hq Hsa Hmap Himage)) as Hsum.
  apply (hcs_addition_transport M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag0 tag1 p p r p q q
    Ht0 Ht1 Hneq Hpcore Hpcore Hrcore Hpcore Hqcore Hqcore); [| | |exact Hsum].
  - exact (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM p Hpcore).
  - apply (hcs_equinumerous_symmetric M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM p r Hpcore Hrcore).
    exists f. exact Hbij.
  - exact (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM q Hqcore).
Qed.

Theorem hcs_exp_successor M (classic : h_classical) : hs_model M -> forall tag0 tag1 a sa ea esa sum,
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> ~ hs_equality M tag0 tag1 ->
  hss_rank_core M a -> hss_rank_core M sa -> hss_rank_core M ea -> hss_rank_core M esa -> hss_rank_core M sum ->
  hcs_successor M a sa -> hcs_exponent M a ea -> hcs_exponent M sa esa ->
  hcs_addition M tag0 tag1 ea ea sum -> hcs_equinumerous M esa sum.
Proof.
  intros HM tag0 tag1 a sa ea esa sum Ht0 Ht1 Hneq Ha Hsa Hea Hesa Hsum
    [as' [Has' Eas']] [p [Hp Epea]] Hes' Hdouble.
  pose proof (hcs_adjoin_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a a as' Ha Ha Has') as Hascore.
  pose proof (hcs_pow_core M classic (hn_rank_core_laws classic) HM a p Ha Hp) as Hpcore.
  pose proof (hcs_exponent_transport M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM sa as' esa esa
    Hsa Hascore Hesa Hesa
    (hcs_equinumerous_symmetric M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM as' sa Hascore Hsa Eas')
    (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM esa Hesa) Hes')
    as [q [Hq Eqesa]].
  pose proof (hcs_pow_core M classic (hn_rank_core_laws classic) HM as' q Hascore Hq) as Hqcore.
  pose proof (hcs_pow_successor M classic HM tag0 tag1 a as' p q Ht0 Ht1 Hneq Ha Has' Hp Hq) as Hpq.
  pose proof (hcs_addition_transport M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag0 tag1 p ea p ea q esa
    Ht0 Ht1 Hneq Hpcore Hea Hpcore Hea Hqcore Hesa Epea Epea Eqesa Hpq) as Hsum'.
  exact (hcs_addition_functional M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag0 tag1 ea ea esa sum
    Ht0 Ht1 Hea Hea Hesa Hsum Hsum' Hdouble).
Qed.

Print Assumptions hcs_exp_zero.
Print Assumptions hcs_function_image_bijection.
Print Assumptions hcs_pow_successor.
Print Assumptions hcs_exp_successor.
