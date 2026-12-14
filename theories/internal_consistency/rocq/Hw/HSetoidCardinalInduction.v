(** Formula-indexed cardinal induction on actual rank-core representatives.
    The induction principle is obtained from internally Kuratowski finite
    sets and syntactic H Separation. No arbitrary-predicate set induction
    is introduced. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories HSetSemantics HSetoidSemantics
  HSetoidFacts HSetoidRankCore HSetoidFiniteRank HSetoidCardinalSets
  HSetoidCardinalRelations HSetoidCardinalEquivalence HSetoidFiniteSets
  HSetoidCardinalOperations HSetoidCardinalBijections HSetoidCoreFinite
  HNativeLaws.
Unset Implicit Arguments.


Theorem hcs_fresh_adjoin_is_successor M (classic : h_classical) (HM : hs_model M) a u b :
  hss_rank_core M a -> hss_rank_core M b ->
  ~ hs_membership M u a -> hcs_adjoin M a u b -> hcs_successor M a b.
Proof.
  intros Ha Hb Hua Hab.
  destruct (hcs_adjoin_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a a Ha Ha)
    as [s [Hs Hjoin]].
  exists s. split; [exact Hjoin|].
  apply (hcs_fresh_adjoin_equinumerous M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a a a u s b Hs Hb).
  - exact (hcs_core_no_self M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) (hn_regularity_laws classic) HM a Ha).
  - exact Hua.
  - exact Hjoin.
  - exact Hab.
  - exact (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a Ha).
Qed.

Theorem hcs_adjoin_successor_or_equal M (classic : h_classical) (HM : hs_model M) a u b :
  hss_rank_core M a -> hss_rank_core M b ->
  hcs_adjoin M a u b -> hs_equality M a b \/ hcs_successor M a b.
Proof.
  intros Ha Hb Hab.
  assert (Hcase : hs_membership M u a \/ ~ hs_membership M u a) by (apply classic; tauto).
  destruct Hcase as [Hua|Hua].
  - left. apply (proj2 (hs_model_extensionality M classic HM a b)).
    intro z. split.
    + intro Hz. apply (proj2 (Hab z)). now left.
    + intro Hz. destruct (proj1 (Hab z) Hz) as [Hza|Ezu]; [exact Hza|].
      exact (proj2 (hs_model_membership_congruent M classic HM z u a a Ezu
        (hs_model_reflexive M HM a)) Hua).
  - right. exact (hcs_fresh_adjoin_is_successor M classic HM a u b Ha Hb Hua Hab).
Qed.

Theorem hcs_cardinal_formula_induction M (classic : h_classical) (HM : hs_model M) a p rho :
  hss_rank_core M a -> formula_wf TH p = true ->
  (forall e, hss_rank_core M e -> hss_empty M e ->
    hs_formula_denote M (hs_extend M e rho) p) ->
  (forall x y, hss_rank_core M x -> hss_rank_core M y ->
    hcs_successor M x y -> hs_formula_denote M (hs_extend M x rho) p ->
    hs_formula_denote M (hs_extend M y rho) p) ->
  hs_formula_denote M (hs_extend M a rho) p.
Proof.
  intros Ha Hp Hbase Hstep.
  apply (hcs_actual_core_formula_induction M classic HM a p rho Ha Hp).
  - intros e He. apply Hbase; [|exact He].
    apply (hss_rank_core_subset_closed M classic HM e a Ha).
    intros z Hz. exfalso. exact (He z Hz).
  - intros x u y Hxa Hua Hjoin Hpx.
    pose proof (hss_rank_core_subset_closed M classic HM x a Ha Hxa) as Hx.
    pose proof (hss_rank_core_transitive M (hn_rank_core_laws classic) HM u a Ha Hua) as Hu.
    pose proof (hcs_adjoin_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM x u y Hx Hu Hjoin) as Hy.
    destruct (hcs_adjoin_successor_or_equal M classic HM x u y Hx Hy Hjoin) as [Exy|Hsucc].
    + assert (E : forall i, hs_equality M (hs_extend M x rho i) (hs_extend M y rho i)).
      { intros [|i]; cbn [hs_extend]; [exact Exy|now apply hs_model_reflexive]. }
      exact (proj1 (hs_formula_denote_proper M classic HM (hs_extend M x rho)
        (hs_extend M y rho) p E) Hpx).
    + exact (Hstep x y Hx Hy Hsucc Hpx).
Qed.


Print Assumptions hcs_fresh_adjoin_is_successor.
Print Assumptions hcs_adjoin_successor_or_equal.
Print Assumptions hcs_cardinal_formula_induction.
