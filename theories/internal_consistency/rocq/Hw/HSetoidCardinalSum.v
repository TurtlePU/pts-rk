(** The exact cardinal addition zero and successor laws. The H theorem
    interfaces are instantiated by direct native Rocq proofs. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidRankCore HSetoidFiniteRank HSetoidCoreModel HSetoidCardinalSets HSetoidCardinalRelations
  HSetoidCardinalEquivalence HSetoidFiniteSets HSetoidFinitePowerset HSetoidDefinableGraphs
  HSetoidCardinalOperations HSetoidCardinalBijections HSetoidCardinalFunctoriality
  HSetoidCardinalCoproduct HSetoidCardinalAlgebra HNativeLaws.
Unset Implicit Arguments.

Theorem hcs_tagged_copy_equinumerous M (classic : h_classical) : hs_model M -> forall a tag p,
  hss_rank_core M a -> hss_rank_core M tag -> hss_rank_core M p ->
  (forall t, hs_membership M t p <-> exists x, hs_membership M x a /\ hcs_opair M x tag t) ->
  hcs_equinumerous M p a.
Proof.
  intros HM a tag p Ha Htag Hp Hcopy.
  set (relation := h_opair_formula (Var 1) (Var 2) (Var 0)).
  assert (Hlanguage : formula_wf TH relation = true) by (vm_compute; reflexivity).
  assert (E : forall x y, hcs_relation_denote M (fun _ => tag) relation x y <-> hcs_opair M y tag x).
  { intros x y. unfold hcs_relation_denote,relation. rewrite (hcs_opair_formula_denote M classic). reflexivity. }
  apply (hcs_definable_bijection M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM (fun _ => tag)
    relation p a Hlanguage Hp Ha).
  - intros x Hx. destruct (proj1 (Hcopy x) Hx) as [y [Hy Hop]]. exists y. split; [exact Hy|now apply (proj2 (E x y))].
  - intros x y z Hx Hy Hz Rxy Rxz. apply E in Rxy. apply E in Rxz.
    exact (proj1 (hcs_opair_injective M classic HM y tag z tag x Rxy Rxz)).
  - intros x y z Hx Hy Hz Rxz Ryz. apply E in Rxz. apply E in Ryz.
    exact (hcs_opair_unique M classic HM z tag x y Rxz Ryz).
  - intros y Hy.
    destruct (hcs_opair_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM y tag
      (hss_rank_core_transitive M (hn_rank_core_laws classic) HM y a Ha Hy) Htag) as [x [Hxcore Hop]].
    exists x. split; [apply (proj2 (Hcopy x)); exists y; auto|now apply (proj2 (E x y))].
Qed.

Theorem hcs_disjoint_union_addition M (classic : h_classical) : hs_model M -> forall tag0 tag1 a b c,
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> ~ hs_equality M tag0 tag1 ->
  hss_rank_core M a -> hss_rank_core M b -> hcs_disjoint M a b -> hcs_union M a b c ->
  hcs_addition M tag0 tag1 a b c.
Proof.
  intros HM tag0 tag1 a b c Ht0 Ht1 Hneq Ha Hb Hab Hunion.
  destruct (hcs_pair_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag0 tag0 Ht0 Ht0)
    as [s0 [Hs0core Hs0]].
  destruct (hcs_pair_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag1 tag1 Ht1 Ht1)
    as [s1 [Hs1core Hs1]].
  destruct (hcs_product_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a s0 Ha Hs0core)
    as [p0 [Hp0core Hp0]].
  destruct (hcs_product_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM b s1 Hb Hs1core)
    as [p1 [Hp1core Hp1]].
  destruct (hcs_coproduct_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag0 tag1 a b Ht0 Ht1 Ha Hb)
    as [d [Hd Hcoprod]]. exists d. split; [exact Hcoprod|].
  apply (hcs_disjoint_union_equinumerous M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM p0 p1 a b d c
    Hp0core Hp1core Ha Hb).
  - exact (hcs_tagged_products_disjoint M classic HM a b tag0 tag1 s0 s1 p0 p1 Hneq Hs0 Hs1 Hp0 Hp1).
  - exact Hab.
  - exact (hcs_coproduct_as_union M classic HM a b tag0 tag1 s0 s1 p0 p1 d Hs0 Hs1 Hp0 Hp1 Hcoprod).
  - exact Hunion.
  - exact (hcs_tagged_copy_equinumerous M classic HM a tag0 p0 Ha Ht0 Hp0core
      (hcs_product_singleton M classic HM a tag0 s0 p0 Hs0 Hp0)).
  - exact (hcs_tagged_copy_equinumerous M classic HM b tag1 p1 Hb Ht1 Hp1core
      (hcs_product_singleton M classic HM b tag1 s1 p1 Hs1 Hp1)).
Qed.

Theorem hcs_add_zero M (classic : h_classical) : hs_model M -> forall tag0 tag1 a z r,
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> hss_rank_core M a ->
  hss_rank_core M z -> hss_rank_core M r -> hss_empty M z ->
  hcs_addition M tag0 tag1 a z r -> hcs_equinumerous M r a.
Proof.
  intros HM tag0 tag1 a z r Ht0 Ht1 Ha Hz Hr Hempty [p [Hp Epr]].
  pose proof (hcs_coproduct_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag0 tag1 a z p Ht0 Ht1 Ha Hz Hp) as Hpcore.
  apply (hcs_cardinal_output_unique M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM p p r a
    Hpcore Hr Ha (hs_model_reflexive M HM p) Epr).
  apply (hcs_tagged_copy_equinumerous M classic HM a tag0 p Ha Ht0 Hpcore). intro t. split.
  - intro Ht. destruct (proj1 (Hp t) Ht) as [Hleft|[x [Hx Hop]]]; [exact Hleft|]. exfalso. exact (Hempty x Hx).
  - intro Ht. apply (proj2 (Hp t)). now left.
Qed.

Theorem hcs_coproduct_adjoin M (classic : h_classical) : hs_model M -> forall tag0 tag1 a b v b' p q t,
  hcs_adjoin M b v b' -> hcs_coproduct M tag0 tag1 a b p -> hcs_coproduct M tag0 tag1 a b' q ->
  hcs_opair M v tag1 t -> hcs_adjoin M p t q.
Proof.
  intros HM tag0 tag1 a b v b' p q t Hjoin Hp Hq Hop z. split.
  - intro Hz. destruct (proj1 (Hq z) Hz) as [Hleft|[x [Hx Hxz]]].
    + left. apply (proj2 (Hp z)). now left.
    + destruct (proj1 (Hjoin x) Hx) as [Hxb|Exv].
      * left. apply (proj2 (Hp z)). right. exists x. auto.
      * right. exact (hcs_opair_congruence M classic HM x tag1 v tag1 z t
          Exv (hs_model_reflexive M HM tag1) Hxz Hop).
  - intros [Hzp|Ezt].
    + destruct (proj1 (Hp z) Hzp) as [Hleft|[x [Hx Hxz]]]; apply (proj2 (Hq z)); [now left|].
      right. exists x. split; [apply (proj2 (Hjoin x)); now left|exact Hxz].
    + apply (proj2 (Hq z)). right. exists v. split.
      * apply (proj2 (Hjoin v)). right. now apply hs_model_reflexive.
      * apply (hcs_opair_transport M classic HM v v tag1 tag1 t z
          (hs_model_reflexive M HM v) (hs_model_reflexive M HM tag1));
          [now apply hs_model_symmetric|exact Hop].
Qed.

Theorem hcs_coproduct_fresh M (classic : h_classical) : hs_model M -> forall tag0 tag1 a b v p t,
  ~ hs_equality M tag0 tag1 -> ~ hs_membership M v b ->
  hcs_coproduct M tag0 tag1 a b p -> hcs_opair M v tag1 t -> ~ hs_membership M t p.
Proof.
  intros HM tag0 tag1 a b v p t Hneq Hfresh Hp Hop Htp.
  destruct (proj1 (Hp t) Htp) as [[x [Hx Hxt]]|[y [Hy Hyt]]].
  - exact (Hneq (proj2 (hcs_opair_injective M classic HM x tag0 v tag1 t Hxt Hop))).
  - pose proof (proj1 (hcs_opair_injective M classic HM y tag1 v tag1 t Hyt Hop)) as Eyv.
    apply Hfresh. apply (proj1 (hs_model_membership_congruent M classic HM y v b b Eyv (hs_model_reflexive M HM b))). exact Hy.
Qed.

Theorem hcs_coproduct_successor M (classic : h_classical) : hs_model M -> forall tag0 tag1 a b bs p q,
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> ~ hs_equality M tag0 tag1 ->
  hss_rank_core M a -> hss_rank_core M b -> hcs_adjoin M b b bs ->
  hcs_coproduct M tag0 tag1 a b p -> hcs_coproduct M tag0 tag1 a bs q -> hcs_successor M p q.
Proof.
  intros HM tag0 tag1 a b bs p q Ht0 Ht1 Hneq Ha Hb Hbs Hp Hq.
  pose proof (hcs_adjoin_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM b b bs Hb Hb Hbs) as Hbscore.
  pose proof (hcs_coproduct_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag0 tag1 a b p Ht0 Ht1 Ha Hb Hp) as Hpcore.
  pose proof (hcs_coproduct_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag0 tag1 a bs q Ht0 Ht1 Ha Hbscore Hq) as Hqcore.
  destruct (hcs_opair_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM b tag1 Hb Ht1) as [t [Ht Hop]].
  pose proof (hcs_coproduct_adjoin M classic HM tag0 tag1 a b b bs p q t Hbs Hp Hq Hop) as Hjoin.
  destruct (hcs_adjoin_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM p p Hpcore Hpcore) as [s [Hscore Hs]].
  exists s. split; [exact Hs|].
  apply (hcs_equinumerous_symmetric M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM q s Hqcore Hscore).
  apply (hcs_fresh_adjoin_equinumerous M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM p p t p q s Hqcore Hscore).
  - exact (hcs_coproduct_fresh M classic HM tag0 tag1 a b b p t Hneq
      (hcs_core_no_self M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) (hn_regularity_laws classic) HM b Hb) Hp Hop).
  - exact (hcs_core_no_self M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) (hn_regularity_laws classic) HM p Hpcore).
  - exact Hjoin.
  - exact Hs.
  - exact (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM p Hpcore).
Qed.

Theorem hcs_add_successor M (classic : h_classical) : hs_model M -> forall tag0 tag1 a b sb ab lhs rhs,
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> ~ hs_equality M tag0 tag1 ->
  hss_rank_core M a -> hss_rank_core M b -> hss_rank_core M sb -> hss_rank_core M ab ->
  hss_rank_core M lhs -> hss_rank_core M rhs ->
  hcs_successor M b sb -> hcs_addition M tag0 tag1 a b ab ->
  hcs_addition M tag0 tag1 a sb lhs -> hcs_successor M ab rhs -> hcs_equinumerous M lhs rhs.
Proof.
  intros HM tag0 tag1 a b sb ab lhs rhs Ht0 Ht1 Hneq Ha Hb Hsb Hab Hlhs Hrhs
    [bs [Hbs Ebs]] [p [Hp Epab]] Hlhsadd Hr.
  pose proof (hcs_adjoin_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM b b bs Hb Hb Hbs) as Hbscore.
  pose proof (hcs_coproduct_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag0 tag1 a b p Ht0 Ht1 Ha Hb Hp) as Hpcore.
  pose proof (hcs_addition_transport M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag0 tag1 a a sb bs lhs lhs
    Ht0 Ht1 Hneq Ha Ha Hsb Hbscore Hlhs Hlhs
    (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a Ha)
    (hcs_equinumerous_symmetric M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM bs sb Hbscore Hsb Ebs)
    (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM lhs Hlhs) Hlhsadd)
    as [q [Hq Eqlhs]].
  pose proof (hcs_coproduct_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM tag0 tag1 a bs q Ht0 Ht1 Ha Hbscore Hq) as Hqcore.
  pose proof (hcs_coproduct_successor M classic HM tag0 tag1 a b bs p q Ht0 Ht1 Hneq Ha Hb Hbs Hp Hq) as Hpq.
  pose proof (hcs_successor_transport M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) (hn_regularity_laws classic) HM p ab q lhs
    Hpcore Hab Hqcore Hlhs Epab Eqlhs Hpq) as Hsucc.
  exact (hcs_successor_functional M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM ab lhs rhs Hab Hlhs Hrhs Hsucc Hr).
Qed.

Print Assumptions hcs_tagged_copy_equinumerous.
Print Assumptions hcs_disjoint_union_addition.
Print Assumptions hcs_add_zero.
Print Assumptions hcs_coproduct_successor.
Print Assumptions hcs_add_successor.
