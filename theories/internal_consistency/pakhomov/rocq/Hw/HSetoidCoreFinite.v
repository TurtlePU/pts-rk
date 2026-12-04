(** Every object of the actual rank core is internally Kuratowski finite.
    Natural-cut induction is derived from regularity and syntactic Separation;
    no external enumeration of a model's finite sets is assumed. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation HInterpretation
  HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore
  HSetoidFiniteRank HSetoidCoreModel HSetoidCoreInduction HSetoidCardinalSets
  HSetoidCardinalRelations HSetoidFiniteSets HSetoidFiniteImages HSetoidFinitePowerset
  HNativeLaws.
Unset Implicit Arguments.

Definition hcs_finite_subset_property :=
  All (Imp (subset (Var 0) (Var 1)) (hcs_finite_formula (Var 0))).
Theorem hcs_finite_subset_property_language : formula_wf TH hcs_finite_subset_property = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hcs_finite_subset_property_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_finite_subset_property <->
  forall b, hss_subset M b (rho 0) -> hcs_finite M b.
Proof.
  unfold hcs_finite_subset_property. rewrite hss_denote_all. setoid_rewrite hss_denote_imp.
  setoid_rewrite hss_subset_denote. setoid_rewrite (hcs_finite_formula_denote M classic).
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hcs_finite_subset M (classic : h_classical)
    (rank_laws : h_rank_core_laws) : hs_model M -> forall a b,
  hss_rank_core M a -> hcs_finite M a -> hss_subset M b a -> hcs_finite M b.
Proof.
  intros HM a b Ha Hfinite Hba.
  assert (Hproperty : hs_formula_denote M (hs_extend M a (fun _ => a)) hcs_finite_subset_property).
  { apply (hcs_finite_formula_induction M classic rank_laws HM a hcs_finite_subset_property
      (fun _ => a) Ha Hfinite hcs_finite_subset_property_language).
    - intros e He. apply (proj2 (hcs_finite_subset_property_denote M classic _)). cbn [hs_extend].
      intros c Hce. apply hcs_finite_empty. intros z Hz. exact (He z (Hce z Hz)).
    - intros x u y Hxa Hua Hxy Hpx.
      pose proof ((proj1 (hcs_finite_subset_property_denote M classic _)) Hpx) as Hsubfinite.
      cbn [hs_extend] in Hsubfinite.
      apply (proj2 (hcs_finite_subset_property_denote M classic _)). cbn [hs_extend].
      intros c Hcy.
      assert (Hcase : hs_membership M u c \/ ~ hs_membership M u c) by (apply classic; tauto).
      destruct Hcase as [Huc|Hnotuc].
      + assert (Hccore : hss_rank_core M c).
        { apply (hss_rank_core_subset_closed M classic HM c a Ha).
          eapply hss_subset_trans; [exact Hcy|]. exact (hcs_adjoin_subset M classic HM x u y a Hxy Hxa Hua). }
        destruct (hcs_remove_core_exists M classic HM c u Hccore) as [d [Hd Hspec]].
        assert (Hdx : hss_subset M d x).
        { intros z Hz. destruct (proj1 (Hspec z) Hz) as [Hzc Hzu].
          destruct (proj1 (Hxy z) (Hcy z Hzc)) as [Hzx|Ezu]; [exact Hzx|contradiction]. }
        apply (hcs_finite_adjoin M HM d u c (Hsubfinite d Hdx)). intro z. split.
        * intro Hzc. assert (Hcase' : hs_equality M z u \/ ~ hs_equality M z u) by (apply classic; tauto).
          destruct Hcase' as [Ezu|Hzu]; [now right|left; apply (proj2 (Hspec z)); auto].
        * intros [Hzd|Ezu]; [exact (proj1 (proj1 (Hspec z) Hzd))|].
          apply (proj2 (hs_model_membership_congruent M classic HM z u c c Ezu (hs_model_reflexive M HM c))). exact Huc.
      + apply Hsubfinite. intros z Hzc.
        destruct (proj1 (Hxy z) (Hcy z Hzc)) as [Hzx|Ezu]; [exact Hzx|]. exfalso. apply Hnotuc.
        apply (proj1 (hs_model_membership_congruent M classic HM z u c c Ezu (hs_model_reflexive M HM c))). exact Hzc. }
  exact ((proj1 (hcs_finite_subset_property_denote M classic _)) Hproperty b Hba).
Qed.

Definition hcs_finite_level_property := hcs_finite_formula (vh (Var 0)).
Theorem hcs_finite_level_property_language : formula_wf TH hcs_finite_level_property = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hcs_finite_level_property_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_finite_level_property <-> hcs_finite M (hs_hierarchy M (rho 0)).
Proof. unfold hcs_finite_level_property. rewrite (hcs_finite_formula_denote M classic). reflexivity. Qed.

Theorem hcs_core_nat_level_finite M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws)
    (regularity_laws : h_regularity_laws) : hs_model M -> forall a,
  hss_core_nat M a -> hcs_finite M (hs_hierarchy M a).
Proof.
  intros HM a Ha. apply (proj1 (hcs_finite_level_property_denote M classic (hs_extend M a (fun _ => a)))).
  apply (hss_core_nat_formula_induction M classic rank_laws regularity_laws HM
    hcs_finite_level_property (fun _ => a) hcs_finite_level_property_language); [| |exact Ha].
  - intros e He Heempty. apply (proj2 (hcs_finite_level_property_denote M classic _)). cbn [hs_extend].
    apply hcs_finite_empty. exact (hss_empty_v M classic HM e Heempty).
  - intros x y Hx Hy Hxy Hpx.
    apply (hcs_finite_level_property_denote M classic _) in Hpx. cbn [hs_extend] in Hpx.
    apply (proj2 (hcs_finite_level_property_denote M classic _)). cbn [hs_extend].
    apply (hcs_finite_pow M classic rank_laws trichotomy_laws HM (hs_hierarchy M x) (hs_hierarchy M y)).
    + apply (hss_rank_core_vclosed M rank_laws HM).
      exact (hss_core_nat_in_core M classic rank_laws HM x Hx).
    + exact Hpx.
    + exact (hss_v_successor_pow M classic rank_laws HM x y Hxy).
Qed.

Theorem hcs_rank_core_finite M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws)
    (regularity_laws : h_regularity_laws) : hs_model M -> forall a,
  hss_rank_core M a -> hcs_finite M a.
Proof.
  intros HM a [n [Hn Han]].
  apply (hcs_finite_subset M classic rank_laws HM (hs_hierarchy M n) a).
  - apply (hss_rank_core_vclosed M rank_laws HM).
    exact (hss_core_nat_in_core M classic rank_laws HM n Hn).
  - exact (hcs_core_nat_level_finite M classic rank_laws trichotomy_laws regularity_laws HM n Hn).
  - exact (hss_v_transitive M rank_laws HM n a Han).
Qed.

Theorem hcs_actual_rank_core_finite M (classic : h_classical) : hs_model M -> forall a,
  hss_rank_core M a -> hcs_finite M a.
Proof.
  exact (hcs_rank_core_finite M classic (hn_rank_core_laws classic)
    (hn_ordinal_trichotomy_laws classic) (hn_regularity_laws classic)).
Qed.

Theorem hcs_actual_core_formula_induction M (classic : h_classical) : hs_model M -> forall a p rho,
  hss_rank_core M a -> formula_wf TH p = true ->
  (forall e, hss_empty M e -> hs_formula_denote M (hs_extend M e rho) p) ->
  (forall x u y, hss_subset M x a -> hs_membership M u a -> hcs_adjoin M x u y ->
    hs_formula_denote M (hs_extend M x rho) p -> hs_formula_denote M (hs_extend M y rho) p) ->
  hs_formula_denote M (hs_extend M a rho) p.
Proof.
  intros HM a p rho Ha Hp Hbase Hstep.
  exact (hcs_finite_formula_induction M classic (hn_rank_core_laws classic) HM a p rho Ha
    (hcs_actual_rank_core_finite M classic HM a Ha) Hp Hbase Hstep).
Qed.

Print Assumptions hcs_finite_subset.
Print Assumptions hcs_core_nat_level_finite.
Print Assumptions hcs_rank_core_finite.
Print Assumptions hcs_actual_rank_core_finite.
Print Assumptions hcs_actual_core_formula_induction.
