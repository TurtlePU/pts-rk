(** Disjoint unions of bijections, and functoriality of the tagged addition
    construction. The union of graphs is an actual core set. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidRankCore HSetoidCardinalSets HSetoidCardinalRelations HSetoidCardinalEquivalence
  HSetoidFiniteSets HSetoidCardinalOperations HSetoidCardinalBijections HSetoidCardinalFunctoriality.
Unset Implicit Arguments.

Definition hcs_disjoint M a b := forall x, hs_membership M x a -> ~ hs_membership M x b.

Theorem hcs_edge_union M f g h : hcs_union M f g h -> forall x y,
  hcs_edge M h x y <-> hcs_edge M f x y \/ hcs_edge M g x y.
Proof.
  intros H x y. split.
  - intros [t [Ht Hop]]. destruct (proj1 (H t) Ht) as [Htf|Htg];
      [left|right]; exists t; auto.
  - intros [[t [Ht Hop]]|[t [Ht Hop]]]; exists t; split; try exact Hop;
      apply (proj2 (H t)); auto.
Qed.

Theorem hcs_disjoint_union_equinumerous M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a b c d p q,
  hss_rank_core M a -> hss_rank_core M b -> hss_rank_core M c -> hss_rank_core M d ->
  hcs_disjoint M a b -> hcs_disjoint M c d -> hcs_union M a b p -> hcs_union M c d q ->
  hcs_equinumerous M a c -> hcs_equinumerous M b d -> hcs_equinumerous M p q.
Proof.
  intros HM a b c d p q Ha Hb Hc Hd Hab Hcd Hp Hq [f Hfbij] [g Hgbij].
  pose proof (hcb_function M f a c Hfbij) as Hf.
  pose proof (hcb_function M g b d Hgbij) as Hg.
  pose proof (hcs_function_core M classic rank_laws trichotomy_laws HM f a c Ha Hc Hf) as Hfcore.
  pose proof (hcs_function_core M classic rank_laws trichotomy_laws HM g b d Hb Hd Hg) as Hgcore.
  destruct (hcs_union_core_exists M classic rank_laws trichotomy_laws HM f g Hfcore Hgcore)
    as [h [Hhcore Hunion]]. pose proof (hcs_edge_union M f g h Hunion) as E.
  exists h. constructor.
  - constructor.
    + intros t Ht. destruct (proj1 (Hunion t) Ht) as [Htf|Htg].
      * destruct (hcf_typed M f a c Hf t Htf) as [x [y [Hx [Hy Hop]]]].
        exists x,y. split; [apply (proj2 (Hp x)); now left|]. split; [apply (proj2 (Hq y)); now left|exact Hop].
      * destruct (hcf_typed M g b d Hg t Htg) as [x [y [Hx [Hy Hop]]]].
        exists x,y. split; [apply (proj2 (Hp x)); now right|]. split; [apply (proj2 (Hq y)); now right|exact Hop].
    + intros x Hx. destruct (proj1 (Hp x) Hx) as [Hxa|Hxb].
      * destruct (hcf_total M f a c Hf x Hxa) as [y [Hy Hxy]]. exists y. split.
        -- apply (proj2 (Hq y)). now left.
        -- apply (proj2 (E x y)). now left.
      * destruct (hcf_total M g b d Hg x Hxb) as [y [Hy Hxy]]. exists y. split.
        -- apply (proj2 (Hq y)). now right.
        -- apply (proj2 (E x y)). now right.
    + intros x y z Hxy Hxz. apply E in Hxy. apply E in Hxz.
      destruct Hxy as [Hxy|Hxy]; destruct Hxz as [Hxz|Hxz].
      * exact (hcf_functional M f a c Hf x y z Hxy Hxz).
      * exfalso. exact (Hab x (proj1 (hcs_function_edge_types M classic HM f a c x y Hf Hxy))
          (proj1 (hcs_function_edge_types M classic HM g b d x z Hg Hxz))).
      * exfalso. exact (Hab x (proj1 (hcs_function_edge_types M classic HM f a c x z Hf Hxz))
          (proj1 (hcs_function_edge_types M classic HM g b d x y Hg Hxy))).
      * exact (hcf_functional M g b d Hg x y z Hxy Hxz).
  - intros x y z Hxz Hyz. apply E in Hxz. apply E in Hyz.
    destruct Hxz as [Hxz|Hxz]; destruct Hyz as [Hyz|Hyz].
    + exact (hcb_injective M f a c Hfbij x y z Hxz Hyz).
    + exfalso. exact (Hcd z (proj2 (hcs_function_edge_types M classic HM f a c x z Hf Hxz))
        (proj2 (hcs_function_edge_types M classic HM g b d y z Hg Hyz))).
    + exfalso. exact (Hcd z (proj2 (hcs_function_edge_types M classic HM f a c y z Hf Hyz))
        (proj2 (hcs_function_edge_types M classic HM g b d x z Hg Hxz))).
    + exact (hcb_injective M g b d Hgbij x y z Hxz Hyz).
  - intros y Hy. destruct (proj1 (Hq y) Hy) as [Hyc|Hyd].
    + destruct (hcb_surjective M f a c Hfbij y Hyc) as [x [Hx Hxy]]. exists x. split.
      * apply (proj2 (Hp x)). now left.
      * apply (proj2 (E x y)). now left.
    + destruct (hcb_surjective M g b d Hgbij y Hyd) as [x [Hx Hxy]]. exists x. split.
      * apply (proj2 (Hp x)). now right.
      * apply (proj2 (E x y)). now right.
Qed.

Theorem hcs_product_singleton M (classic : h_classical) : hs_model M -> forall a tag s p,
  hcs_pair M tag tag s -> hcs_product M a s p -> forall t,
  hs_membership M t p <-> exists x, hs_membership M x a /\ hcs_opair M x tag t.
Proof.
  intros HM a tag s p Hs Hp t. split.
  - intro Ht. destruct (proj1 (Hp t) Ht) as [x [Hx [y [Hy Hop]]]].
    assert (Eyt : hs_equality M y tag) by (destruct (proj1 (Hs y) Hy); assumption).
    exists x. split; [exact Hx|].
    exact (hcs_opair_transport M classic HM x x y tag t t
      (hs_model_reflexive M HM x) Eyt (hs_model_reflexive M HM t) Hop).
  - intros [x [Hx Hop]]. apply (proj2 (Hp t)). exists x. split; [exact Hx|].
    exists tag. split; [exact (hcs_pair_left M HM tag tag s Hs)|exact Hop].
Qed.

Theorem hcs_tagged_products_disjoint M (classic : h_classical) : hs_model M -> forall a b tag0 tag1 s0 s1 p q,
  ~ hs_equality M tag0 tag1 -> hcs_pair M tag0 tag0 s0 -> hcs_pair M tag1 tag1 s1 ->
  hcs_product M a s0 p -> hcs_product M b s1 q -> hcs_disjoint M p q.
Proof.
  intros HM a b tag0 tag1 s0 s1 p q Hneq Hs0 Hs1 Hp Hq t Htp Htq.
  destruct (proj1 (hcs_product_singleton M classic HM a tag0 s0 p Hs0 Hp t) Htp) as [x [Hx Hop]].
  destruct (proj1 (hcs_product_singleton M classic HM b tag1 s1 q Hs1 Hq t) Htq) as [y [Hy Hop']].
  exact (Hneq (proj2 (hcs_opair_injective M classic HM x tag0 y tag1 t Hop Hop'))).
Qed.

Theorem hcs_coproduct_as_union M (classic : h_classical) : hs_model M -> forall a b tag0 tag1 s0 s1 p q c,
  hcs_pair M tag0 tag0 s0 -> hcs_pair M tag1 tag1 s1 -> hcs_product M a s0 p -> hcs_product M b s1 q ->
  hcs_coproduct M tag0 tag1 a b c -> hcs_union M p q c.
Proof.
  intros HM a b tag0 tag1 s0 s1 p q c Hs0 Hs1 Hp Hq Hc t.
  specialize (Hc t).
  pose proof (hcs_product_singleton M classic HM a tag0 s0 p Hs0 Hp t) as Htp.
  pose proof (hcs_product_singleton M classic HM b tag1 s1 q Hs1 Hq t) as Htq.
  tauto.
Qed.

Theorem hcs_coproduct_equinumerous M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall tag0 tag1 a b c d p q,
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> ~ hs_equality M tag0 tag1 ->
  hss_rank_core M a -> hss_rank_core M b -> hss_rank_core M c -> hss_rank_core M d ->
  hcs_coproduct M tag0 tag1 a b p -> hcs_coproduct M tag0 tag1 c d q ->
  hcs_equinumerous M a c -> hcs_equinumerous M b d -> hcs_equinumerous M p q.
Proof.
  intros HM tag0 tag1 a b c d p q Ht0 Ht1 Hneq Ha Hb Hc Hd Hp Hq Eac Ebd.
  destruct (hcs_pair_core_exists M classic rank_laws trichotomy_laws HM tag0 tag0 Ht0 Ht0)
    as [s0 [Hs0core Hs0]].
  destruct (hcs_pair_core_exists M classic rank_laws trichotomy_laws HM tag1 tag1 Ht1 Ht1)
    as [s1 [Hs1core Hs1]].
  destruct (hcs_product_core_exists M classic rank_laws trichotomy_laws HM a s0 Ha Hs0core)
    as [p0 [Hp0core Hp0]].
  destruct (hcs_product_core_exists M classic rank_laws trichotomy_laws HM b s1 Hb Hs1core)
    as [p1 [Hp1core Hp1]].
  destruct (hcs_product_core_exists M classic rank_laws trichotomy_laws HM c s0 Hc Hs0core)
    as [q0 [Hq0core Hq0]].
  destruct (hcs_product_core_exists M classic rank_laws trichotomy_laws HM d s1 Hd Hs1core)
    as [q1 [Hq1core Hq1]].
  apply (hcs_disjoint_union_equinumerous M classic rank_laws trichotomy_laws HM
    p0 p1 q0 q1 p q Hp0core Hp1core Hq0core Hq1core).
  - exact (hcs_tagged_products_disjoint M classic HM a b tag0 tag1 s0 s1 p0 p1 Hneq Hs0 Hs1 Hp0 Hp1).
  - exact (hcs_tagged_products_disjoint M classic HM c d tag0 tag1 s0 s1 q0 q1 Hneq Hs0 Hs1 Hq0 Hq1).
  - exact (hcs_coproduct_as_union M classic HM a b tag0 tag1 s0 s1 p0 p1 p Hs0 Hs1 Hp0 Hp1 Hp).
  - exact (hcs_coproduct_as_union M classic HM c d tag0 tag1 s0 s1 q0 q1 q Hs0 Hs1 Hq0 Hq1 Hq).
  - apply (hcs_product_equinumerous M classic rank_laws trichotomy_laws HM a s0 c s0 p0 q0
      Ha Hs0core Hc Hs0core Hp0 Hq0 Eac).
    exact (hcs_equinumerous_reflexive M classic rank_laws trichotomy_laws HM s0 Hs0core).
  - apply (hcs_product_equinumerous M classic rank_laws trichotomy_laws HM b s1 d s1 p1 q1
      Hb Hs1core Hd Hs1core Hp1 Hq1 Ebd).
    exact (hcs_equinumerous_reflexive M classic rank_laws trichotomy_laws HM s1 Hs1core).
Qed.

Print Assumptions hcs_disjoint_union_equinumerous.
Print Assumptions hcs_product_singleton.
Print Assumptions hcs_coproduct_equinumerous.
