(** Cardinal operation functionality and congruence, for the unchanged
    concrete graph definitions. This file establishes the algebra part of
    the relational EA model; recurrence axioms are proved separately. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidRankCore HSetoidFiniteRank HSetoidCoreModel HSetoidCardinalSets HSetoidCardinalRelations
  HSetoidCardinalEquivalence HSetoidFiniteSets HSetoidFinitePowerset
  HSetoidCardinalOperations HSetoidCardinalBijections HSetoidCardinalFunctoriality HSetoidCardinalCoproduct.
Unset Implicit Arguments.

Theorem hcs_cardinal_output_unique M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall p q x y,
  hss_rank_core M p -> hss_rank_core M x -> hss_rank_core M y -> hs_equality M p q ->
  hcs_equinumerous M p x -> hcs_equinumerous M q y -> hcs_equinumerous M x y.
Proof.
  intros HM p q x y Hp Hx Hy Epq Epx Eqy.
  apply (hcs_equinumerous_transitive M classic rank_laws trichotomy_laws HM x p y Hx Hy).
  - exact (hcs_equinumerous_symmetric M classic rank_laws trichotomy_laws HM p x Hp Hx Epx).
  - apply (proj2 (hcs_equinumerous_set_proper M classic HM p q y y Epq (hs_model_reflexive M HM y))). exact Eqy.
Qed.

Theorem hcs_cardinal_output_transport M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall p q x y,
  hss_rank_core M p -> hss_rank_core M q -> hss_rank_core M x -> hss_rank_core M y ->
  hcs_equinumerous M p q -> hcs_equinumerous M p x -> hcs_equinumerous M x y -> hcs_equinumerous M q y.
Proof.
  intros HM p q x y Hp Hq Hx Hy Epq Epx Exy.
  apply (hcs_equinumerous_transitive M classic rank_laws trichotomy_laws HM q x y Hq Hy); [|exact Exy].
  apply (hcs_equinumerous_transitive M classic rank_laws trichotomy_laws HM q p x Hq Hx); [|exact Epx].
  exact (hcs_equinumerous_symmetric M classic rank_laws trichotomy_laws HM p q Hp Hq Epq).
Qed.

Theorem hcs_successor_functional M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a b c,
  hss_rank_core M a -> hss_rank_core M b -> hss_rank_core M c ->
  hcs_successor M a b -> hcs_successor M a c -> hcs_equinumerous M b c.
Proof.
  intros HM a b c Ha Hb Hc [p [Hp Epb]] [q [Hq Eqc]].
  exact (hcs_cardinal_output_unique M classic rank_laws trichotomy_laws HM p q b c
    (hcs_adjoin_core M classic rank_laws trichotomy_laws HM a a p Ha Ha Hp) Hb Hc
    (hcs_adjoin_unique M classic HM a a p q Hp Hq) Epb Eqc).
Qed.
Theorem hcs_exponent_functional M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a b c,
  hss_rank_core M a -> hss_rank_core M b -> hss_rank_core M c ->
  hcs_exponent M a b -> hcs_exponent M a c -> hcs_equinumerous M b c.
Proof.
  intros HM a b c Ha Hb Hc [p [Hp Epb]] [q [Hq Eqc]].
  exact (hcs_cardinal_output_unique M classic rank_laws trichotomy_laws HM p q b c
    (hcs_pow_core M classic rank_laws HM a p Ha Hp) Hb Hc
    (hss_pow_unique M classic HM a p q Hp Hq) Epb Eqc).
Qed.
Theorem hcs_multiplication_functional M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a b c d,
  hss_rank_core M a -> hss_rank_core M b -> hss_rank_core M c -> hss_rank_core M d ->
  hcs_multiplication M a b c -> hcs_multiplication M a b d -> hcs_equinumerous M c d.
Proof.
  intros HM a b c d Ha Hb Hc Hd [p [Hp Epc]] [q [Hq Eqd]].
  exact (hcs_cardinal_output_unique M classic rank_laws trichotomy_laws HM p q c d
    (hcs_product_core M classic rank_laws trichotomy_laws HM a b p Ha Hb Hp) Hc Hd
    (hcs_product_unique M classic HM a b p q Hp Hq) Epc Eqd).
Qed.
Theorem hcs_addition_functional M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall tag0 tag1 a b c d,
  hss_rank_core M tag0 -> hss_rank_core M tag1 ->
  hss_rank_core M a -> hss_rank_core M b -> hss_rank_core M c -> hss_rank_core M d ->
  hcs_addition M tag0 tag1 a b c -> hcs_addition M tag0 tag1 a b d -> hcs_equinumerous M c d.
Proof.
  intros HM tag0 tag1 a b c d Ht0 Ht1 Ha Hb Hc Hd [p [Hp Epc]] [q [Hq Eqd]].
  exact (hcs_cardinal_output_unique M classic rank_laws trichotomy_laws HM p q c d
    (hcs_coproduct_core M classic rank_laws trichotomy_laws HM tag0 tag1 a b p Ht0 Ht1 Ha Hb Hp) Hc Hd
    (hcs_coproduct_unique M classic HM tag0 tag1 a b p q Hp Hq) Epc Eqd).
Qed.

Theorem hcs_successor_transport M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws)
    (regularity_laws : h_regularity_laws) : hs_model M -> forall a a' b b',
  hss_rank_core M a -> hss_rank_core M a' -> hss_rank_core M b -> hss_rank_core M b' ->
  hcs_equinumerous M a a' -> hcs_equinumerous M b b' -> hcs_successor M a b -> hcs_successor M a' b'.
Proof.
  intros HM a a' b b' Ha Ha' Hb Hb' Ea Eb [p [Hp Epb]].
  pose proof (hcs_adjoin_core M classic rank_laws trichotomy_laws HM a a p Ha Ha Hp) as Hpcore.
  destruct (hcs_adjoin_core_exists M classic rank_laws trichotomy_laws HM a' a' Ha' Ha') as [q [Hqcore Hq]].
  exists q. split; [exact Hq|].
  apply (hcs_cardinal_output_transport M classic rank_laws trichotomy_laws HM p q b b' Hpcore Hqcore Hb Hb');
    [|exact Epb|exact Eb].
  exact (hcs_fresh_adjoin_equinumerous M classic rank_laws trichotomy_laws HM a a' a a' p q Hpcore Hqcore
    (hcs_core_no_self M classic rank_laws trichotomy_laws regularity_laws HM a Ha)
    (hcs_core_no_self M classic rank_laws trichotomy_laws regularity_laws HM a' Ha') Hp Hq Ea).
Qed.
Theorem hcs_exponent_transport M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a a' b b',
  hss_rank_core M a -> hss_rank_core M a' -> hss_rank_core M b -> hss_rank_core M b' ->
  hcs_equinumerous M a a' -> hcs_equinumerous M b b' -> hcs_exponent M a b -> hcs_exponent M a' b'.
Proof.
  intros HM a a' b b' Ha Ha' Hb Hb' Ea Eb [p [Hp Epb]].
  pose proof (hcs_pow_core M classic rank_laws HM a p Ha Hp) as Hpcore.
  destruct (hss_rank_core_pow_total M classic rank_laws HM a' Ha') as [q [Hq Hqcore]].
  exists q. split; [exact Hq|].
  apply (hcs_cardinal_output_transport M classic rank_laws trichotomy_laws HM p q b b' Hpcore Hqcore Hb Hb');
    [|exact Epb|exact Eb].
  exact (hcs_pow_equinumerous M classic rank_laws trichotomy_laws HM a a' p q Ha Ha' Hp Hq Ea).
Qed.
Theorem hcs_multiplication_transport M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a a' b b' c c',
  hss_rank_core M a -> hss_rank_core M a' -> hss_rank_core M b -> hss_rank_core M b' ->
  hss_rank_core M c -> hss_rank_core M c' ->
  hcs_equinumerous M a a' -> hcs_equinumerous M b b' -> hcs_equinumerous M c c' ->
  hcs_multiplication M a b c -> hcs_multiplication M a' b' c'.
Proof.
  intros HM a a' b b' c c' Ha Ha' Hb Hb' Hc Hc' Ea Eb Ec [p [Hp Epc]].
  pose proof (hcs_product_core M classic rank_laws trichotomy_laws HM a b p Ha Hb Hp) as Hpcore.
  destruct (hcs_product_core_exists M classic rank_laws trichotomy_laws HM a' b' Ha' Hb') as [q [Hqcore Hq]].
  exists q. split; [exact Hq|].
  apply (hcs_cardinal_output_transport M classic rank_laws trichotomy_laws HM p q c c' Hpcore Hqcore Hc Hc');
    [|exact Epc|exact Ec].
  exact (hcs_product_equinumerous M classic rank_laws trichotomy_laws HM a b a' b' p q Ha Hb Ha' Hb' Hp Hq Ea Eb).
Qed.
Theorem hcs_addition_transport M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall tag0 tag1 a a' b b' c c',
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> ~ hs_equality M tag0 tag1 ->
  hss_rank_core M a -> hss_rank_core M a' -> hss_rank_core M b -> hss_rank_core M b' ->
  hss_rank_core M c -> hss_rank_core M c' ->
  hcs_equinumerous M a a' -> hcs_equinumerous M b b' -> hcs_equinumerous M c c' ->
  hcs_addition M tag0 tag1 a b c -> hcs_addition M tag0 tag1 a' b' c'.
Proof.
  intros HM tag0 tag1 a a' b b' c c' Ht0 Ht1 Hneq Ha Ha' Hb Hb' Hc Hc' Ea Eb Ec [p [Hp Epc]].
  pose proof (hcs_coproduct_core M classic rank_laws trichotomy_laws HM tag0 tag1 a b p Ht0 Ht1 Ha Hb Hp) as Hpcore.
  destruct (hcs_coproduct_core_exists M classic rank_laws trichotomy_laws HM tag0 tag1 a' b' Ht0 Ht1 Ha' Hb')
    as [q [Hqcore Hq]]. exists q. split; [exact Hq|].
  apply (hcs_cardinal_output_transport M classic rank_laws trichotomy_laws HM p q c c' Hpcore Hqcore Hc Hc');
    [|exact Epc|exact Ec].
  exact (hcs_coproduct_equinumerous M classic rank_laws trichotomy_laws HM tag0 tag1 a b a' b' p q
    Ht0 Ht1 Hneq Ha Hb Ha' Hb' Hp Hq Ea Eb).
Qed.

Theorem hcs_successor_proper M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws)
    (regularity_laws : h_regularity_laws) : hs_model M -> forall a a' b b',
  hss_rank_core M a -> hss_rank_core M a' -> hss_rank_core M b -> hss_rank_core M b' ->
  hcs_equinumerous M a a' -> hcs_equinumerous M b b' -> (hcs_successor M a b <-> hcs_successor M a' b').
Proof.
  intros HM a a' b b' Ha Ha' Hb Hb' Ea Eb. split.
  - exact (hcs_successor_transport M classic rank_laws trichotomy_laws regularity_laws HM a a' b b' Ha Ha' Hb Hb' Ea Eb).
  - apply (hcs_successor_transport M classic rank_laws trichotomy_laws regularity_laws HM a' a b' b Ha' Ha Hb' Hb).
    + exact (hcs_equinumerous_symmetric M classic rank_laws trichotomy_laws HM a a' Ha Ha' Ea).
    + exact (hcs_equinumerous_symmetric M classic rank_laws trichotomy_laws HM b b' Hb Hb' Eb).
Qed.
Theorem hcs_exponent_proper M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a a' b b',
  hss_rank_core M a -> hss_rank_core M a' -> hss_rank_core M b -> hss_rank_core M b' ->
  hcs_equinumerous M a a' -> hcs_equinumerous M b b' -> (hcs_exponent M a b <-> hcs_exponent M a' b').
Proof.
  intros HM a a' b b' Ha Ha' Hb Hb' Ea Eb. split.
  - exact (hcs_exponent_transport M classic rank_laws trichotomy_laws HM a a' b b' Ha Ha' Hb Hb' Ea Eb).
  - apply (hcs_exponent_transport M classic rank_laws trichotomy_laws HM a' a b' b Ha' Ha Hb' Hb).
    + exact (hcs_equinumerous_symmetric M classic rank_laws trichotomy_laws HM a a' Ha Ha' Ea).
    + exact (hcs_equinumerous_symmetric M classic rank_laws trichotomy_laws HM b b' Hb Hb' Eb).
Qed.
Theorem hcs_multiplication_proper M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a a' b b' c c',
  hss_rank_core M a -> hss_rank_core M a' -> hss_rank_core M b -> hss_rank_core M b' ->
  hss_rank_core M c -> hss_rank_core M c' ->
  hcs_equinumerous M a a' -> hcs_equinumerous M b b' -> hcs_equinumerous M c c' ->
  (hcs_multiplication M a b c <-> hcs_multiplication M a' b' c').
Proof.
  intros HM a a' b b' c c' Ha Ha' Hb Hb' Hc Hc' Ea Eb Ec. split.
  - exact (hcs_multiplication_transport M classic rank_laws trichotomy_laws HM a a' b b' c c' Ha Ha' Hb Hb' Hc Hc' Ea Eb Ec).
  - apply (hcs_multiplication_transport M classic rank_laws trichotomy_laws HM a' a b' b c' c Ha' Ha Hb' Hb Hc' Hc).
    + exact (hcs_equinumerous_symmetric M classic rank_laws trichotomy_laws HM a a' Ha Ha' Ea).
    + exact (hcs_equinumerous_symmetric M classic rank_laws trichotomy_laws HM b b' Hb Hb' Eb).
    + exact (hcs_equinumerous_symmetric M classic rank_laws trichotomy_laws HM c c' Hc Hc' Ec).
Qed.
Theorem hcs_addition_proper M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall tag0 tag1 a a' b b' c c',
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> ~ hs_equality M tag0 tag1 ->
  hss_rank_core M a -> hss_rank_core M a' -> hss_rank_core M b -> hss_rank_core M b' ->
  hss_rank_core M c -> hss_rank_core M c' ->
  hcs_equinumerous M a a' -> hcs_equinumerous M b b' -> hcs_equinumerous M c c' ->
  (hcs_addition M tag0 tag1 a b c <-> hcs_addition M tag0 tag1 a' b' c').
Proof.
  intros HM tag0 tag1 a a' b b' c c' Ht0 Ht1 Hneq Ha Ha' Hb Hb' Hc Hc' Ea Eb Ec. split.
  - exact (hcs_addition_transport M classic rank_laws trichotomy_laws HM tag0 tag1 a a' b b' c c'
      Ht0 Ht1 Hneq Ha Ha' Hb Hb' Hc Hc' Ea Eb Ec).
  - apply (hcs_addition_transport M classic rank_laws trichotomy_laws HM tag0 tag1 a' a b' b c' c
      Ht0 Ht1 Hneq Ha' Ha Hb' Hb Hc' Hc).
    + exact (hcs_equinumerous_symmetric M classic rank_laws trichotomy_laws HM a a' Ha Ha' Ea).
    + exact (hcs_equinumerous_symmetric M classic rank_laws trichotomy_laws HM b b' Hb Hb' Eb).
    + exact (hcs_equinumerous_symmetric M classic rank_laws trichotomy_laws HM c c' Hc Hc' Ec).
Qed.

Print Assumptions hcs_successor_functional.
Print Assumptions hcs_exponent_functional.
Print Assumptions hcs_multiplication_functional.
Print Assumptions hcs_addition_functional.
Print Assumptions hcs_successor_proper.
Print Assumptions hcs_exponent_proper.
Print Assumptions hcs_multiplication_proper.
Print Assumptions hcs_addition_proper.
