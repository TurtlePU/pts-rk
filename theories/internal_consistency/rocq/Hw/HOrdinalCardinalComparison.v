(** Comparison of natural ordinals with cardinal representatives.
    All inductions are indexed by the concrete first-order H formulas below.
    The bounds keep every quantified ordinal in the actual intersection cut. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation
  HInterpretation HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidRankCore HSetoidFiniteRank HSetoidCoreInduction HSetoidCardinalSets
  HSetoidCardinalRelations HSetoidCardinalEquivalence HSetoidFiniteSets
  HSetoidFinitePowerset HSetoidCardinalOperations HSetoidCardinalBijections
  HSetoidCardinalOrder HSetoidCardinalAlgebra HNativeLaws.
Unset Implicit Arguments.
Import ListNotations.

Definition hcs_ordinal_le M a b := hs_membership M a b \/ hs_equality M a b.

Theorem hcs_core_nat_proper M (classic : h_classical) (HM : hs_model M) a b :
  hss_core_nat M a -> hs_equality M a b -> hss_core_nat M b.
Proof.
  intros [Ha Hr] E. split.
  - exact (hss_nat_proper M classic HM a b E Ha).
  - intro n. exact (hss_rank_margin_proper M classic HM n a b E (Hr n)).
Qed.

Theorem hcs_core_nat_below M (classic : h_classical) (HM : hs_model M) a b :
  hss_core_nat M b -> hcs_ordinal_le M a b -> hss_core_nat M a.
Proof.
  intros Hb [Hab|Eab].
  - exact (hss_core_nat_member M classic (hn_rank_core_laws classic) HM a b Hb Hab).
  - apply (hcs_core_nat_proper M classic HM b a Hb).
    now apply hs_model_symmetric.
Qed.

Theorem hcs_member_below M (classic : h_classical) (HM : hs_model M) a b c :
  hss_core_nat M c -> hs_membership M a b -> hcs_ordinal_le M b c -> hs_membership M a c.
Proof.
  intros Hc Hab [Hbc|Ebc].
  - exact (proj1 (proj1 (proj1 Hc)) b Hbc a Hab).
  - exact (proj1 (hs_model_membership_congruent M classic HM a a b c
      (hs_model_reflexive M HM a) Ebc) Hab).
Qed.

Theorem hcs_ordinal_le_subset M (classic : h_classical) (HM : hs_model M) a b :
  hss_core_nat M b -> hcs_ordinal_le M a b -> hss_subset M a b.
Proof.
  intros Hb Hab z Hz. exact (hcs_member_below M classic HM z a b Hb Hz Hab).
Qed.

Theorem hcs_core_nat_subset_le M (classic : h_classical) (HM : hs_model M) a b :
  hss_core_nat M a -> hss_core_nat M b -> hss_subset M a b -> hcs_ordinal_le M a b.
Proof.
  intros Ha Hb Hsub.
  destruct (hss_ordinal_trichotomy M classic (hn_ordinal_trichotomy_laws classic) HM a b
    (proj1 (proj1 Ha)) (proj1 (proj1 Hb))) as [Hab|[Eab|Hba]]; [now left|now right|].
  exfalso. apply (hcs_core_no_self M classic (hn_rank_core_laws classic)
    (hn_ordinal_trichotomy_laws classic) (hn_regularity_laws classic) HM b).
  - exact (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM b Hb).
  - exact (Hsub b Hba).
Qed.

Theorem hcs_ordinal_successor_adjoin M a b :
  hss_successor M a b -> hcs_adjoin M a a b.
Proof. intros H z. specialize (H z). unfold hss_successor in *. tauto. Qed.

Theorem hcs_core_nat_successor_cardinal M (classic : h_classical) (HM : hs_model M) a b :
  hss_core_nat M b -> hss_successor M a b -> hcs_successor M a b.
Proof.
  intros Hb Hs. exists b. split; [now apply hcs_ordinal_successor_adjoin|].
  apply (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic)
    (hn_ordinal_trichotomy_laws classic) HM b).
  exact (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM b Hb).
Qed.

Theorem hcs_ordinal_successor_proper M (classic : h_classical) (HM : hs_model M) a a' b b' :
  hs_equality M a a' -> hss_successor M a b -> hss_successor M a' b' -> hs_equality M b b'.
Proof.
  intros Ea Hb Hb'. apply (proj2 (hs_model_extensionality M classic HM b b')).
  intro z. rewrite (Hb z), (Hb' z).
  rewrite (hs_model_equality_congruent M HM z z a a' (hs_model_reflexive M HM z) Ea),
    (hs_model_membership_congruent M classic HM z z a a' (hs_model_reflexive M HM z) Ea).
  reflexivity.
Qed.

Definition hcs_ordinal_rigidity_template :=
  All (Imp (Or (mem (Var 0) (Var 2)) (Eq (Var 0) (Var 2)))
    (Imp (hcs_equinumerous_formula (Var 1) (Var 0)) (Eq (Var 1) (Var 0)))).

Theorem hcs_ordinal_rigidity_language : formula_wf TH hcs_ordinal_rigidity_template = true.
Proof. vm_compute. reflexivity. Qed.

Theorem hcs_ordinal_rigidity_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_ordinal_rigidity_template <->
  forall b, hcs_ordinal_le M b (rho 1) ->
    hcs_equinumerous M (rho 0) b -> hs_equality M (rho 0) b.
Proof.
  change ((forall b,
    hs_formula_denote M (hs_extend M b rho)
      (Or (mem (Var 0) (Var 2)) (Eq (Var 0) (Var 2))) ->
    hs_formula_denote M (hs_extend M b rho) (hcs_equinumerous_formula (Var 1) (Var 0)) ->
    hs_equality M (rho 0) b) <->
    forall b, hcs_ordinal_le M b (rho 1) ->
      hcs_equinumerous M (rho 0) b -> hs_equality M (rho 0) b).
  setoid_rewrite (hcs_equinumerous_formula_denote M classic).
  setoid_rewrite (hss_denote_or M classic).
  cbn [hs_formula_denote hs_term_denote hs_extend mem hcs_ordinal_le]. reflexivity.
Qed.

Theorem hcs_core_nat_cardinal_rigid M (classic : h_classical) (HM : hs_model M) a b :
  hss_core_nat M a -> hss_core_nat M b ->
  hcs_equinumerous M a b -> hs_equality M a b.
Proof.
  intros Ha Hb.
  assert (Hrigid : forall n, hss_core_nat M n ->
      hs_formula_denote M (hs_extend M n (fun _ => b)) hcs_ordinal_rigidity_template).
  { apply (hss_core_nat_formula_induction M classic (hn_rank_core_laws classic)
      (hn_regularity_laws classic) HM hcs_ordinal_rigidity_template (fun _ => b)
      hcs_ordinal_rigidity_language).
    - intros e He He0. apply (proj2 (hcs_ordinal_rigidity_denote M classic _)).
      cbn [hs_extend]. intros c Hcb Hec.
      pose proof (proj1 (hcs_equinumerous_empty M e c Hec) He0) as Hc0.
      apply (proj2 (hs_model_extensionality M classic HM e c)).
      intro z. split; intro Hz; exfalso; [exact (He0 z Hz)|exact (Hc0 z Hz)].
    - intros n s Hn Hs Hns Hpn.
      pose proof (proj1 (hcs_ordinal_rigidity_denote M classic _) Hpn) as IH.
      cbn [hs_extend] in IH.
      apply (proj2 (hcs_ordinal_rigidity_denote M classic _)).
      cbn [hs_extend]. intros c Hcb Esc.
      pose proof (hcs_core_nat_below M classic HM c b Hb Hcb) as Hc.
      destruct (proj2 (proj1 Hc) c (or_intror (hs_model_reflexive M HM c)))
        as [[d [Hdordinal Hdc]]|Hc0].
      + pose proof (hss_successor_member M HM d c Hdc) as Hdcmem.
        pose proof (hss_core_nat_member M classic (hn_rank_core_laws classic) HM d c Hc Hdcmem) as Hd.
        assert (Hdb : hcs_ordinal_le M d b).
        { left. exact (hcs_member_below M classic HM d c b Hb Hdcmem Hcb). }
        assert (End : hcs_equinumerous M n d).
        { apply (hcs_successor_injective M classic HM n d s c).
          - exact (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM n Hn).
          - exact (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM d Hd).
          - exact (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM s Hs).
          - exact (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM c Hc).
          - exact (hcs_core_nat_successor_cardinal M classic HM n s Hs Hns).
          - exact (hcs_core_nat_successor_cardinal M classic HM d c Hc Hdc).
          - exact Esc. }
        exact (hcs_ordinal_successor_proper M classic HM n d s c (IH d Hdb End) Hns Hdc).
      + exfalso. apply (hcs_successor_cardinal_nonzero M HM n s c).
        * exact (hcs_core_nat_successor_cardinal M classic HM n s Hs Hns).
        * exact Hc0.
        * exact Esc. }
  pose proof (proj1 (hcs_ordinal_rigidity_denote M classic _) (Hrigid a Ha)) as H.
  apply H. right. apply hs_model_reflexive, HM.
Qed.

Theorem hcs_core_nat_equinumerous_iff M (classic : h_classical) (HM : hs_model M) a b :
  hss_core_nat M a -> hss_core_nat M b ->
  (hcs_equinumerous M a b <-> hs_equality M a b).
Proof.
  intros Ha Hb. split.
  - exact (hcs_core_nat_cardinal_rigid M classic HM a b Ha Hb).
  - apply (hcs_equinumerous_of_equal M classic (hn_rank_core_laws classic)
      (hn_ordinal_trichotomy_laws classic) HM a b).
    exact (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM a Ha).
Qed.

Definition hcs_ordinal_order_template :=
  Imp (h_instance hcs_order_template [Var 1; Var 0])
    (Or (mem (Var 1) (Var 0)) (Eq (Var 1) (Var 0))).

Theorem hcs_ordinal_order_language : formula_wf TH hcs_ordinal_order_template = true.
Proof. vm_compute. reflexivity. Qed.

Theorem hcs_ordinal_order_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_ordinal_order_template <->
  (hcs_order M (rho 1) (rho 0) -> hcs_ordinal_le M (rho 1) (rho 0)).
Proof.
  unfold hcs_ordinal_order_template. rewrite hss_denote_imp, (hss_denote_or M classic).
  rewrite hss_instance_denote, (hcs_order_template_denote M classic).
  cbn [h_slots hs_term_denote hs_formula_denote mem hcs_ordinal_le]. reflexivity.
Qed.

Theorem hcs_core_nat_order_iff M (classic : h_classical) (HM : hs_model M) a b :
  hss_core_nat M a -> hss_core_nat M b ->
  (hcs_order M a b <-> hcs_ordinal_le M a b).
Proof.
  intros Ha Hb. split.
  - assert (Hord : forall n, hss_core_nat M n ->
      hs_formula_denote M (hs_extend M n (fun _ => a)) hcs_ordinal_order_template).
    { apply (hss_core_nat_formula_induction M classic (hn_rank_core_laws classic)
        (hn_regularity_laws classic) HM hcs_ordinal_order_template (fun _ => a)
        hcs_ordinal_order_language).
      - intros e He He0. apply (proj2 (hcs_ordinal_order_denote M classic _)).
        cbn [hs_extend]. intro Hae. right.
        apply (hcs_core_nat_cardinal_rigid M classic HM a e Ha He).
        apply (proj1 (hcs_order_zero M classic HM a e
          (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM a Ha) He0)), Hae.
      - intros n s Hn Hs Hns Hpn.
        pose proof (proj1 (hcs_ordinal_order_denote M classic _) Hpn) as IH.
        cbn [hs_extend] in IH.
        apply (proj2 (hcs_ordinal_order_denote M classic _)). cbn [hs_extend]. intro Has.
        apply (proj1 (hcs_order_successor M classic HM a n s
          (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM a Ha)
          (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM n Hn)
          (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM s Hs)
          (hcs_core_nat_successor_cardinal M classic HM n s Hs Hns))) in Has.
        destruct Has as [Han|Eas].
        + left. apply (proj2 (Hns a)). destruct (IH Han); tauto.
        + right. exact (hcs_core_nat_cardinal_rigid M classic HM a s Ha Hs Eas). }
    exact (proj1 (hcs_ordinal_order_denote M classic _) (Hord b Hb)).
  - intro Hab. apply (hcs_order_subset M classic HM a b).
    + exact (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM a Ha).
    + exact (hcs_ordinal_le_subset M classic HM a b Hb Hab).
Qed.

Definition hcs_ordinal_subset_cardinal_template :=
  All (Imp (subset (Var 0) (Var 1))
    (Ex (And (Or (mem (Var 0) (Var 2)) (Eq (Var 0) (Var 2)))
      (hcs_equinumerous_formula (Var 1) (Var 0))))).

Theorem hcs_ordinal_subset_cardinal_language :
  formula_wf TH hcs_ordinal_subset_cardinal_template = true.
Proof. vm_compute. reflexivity. Qed.

Theorem hcs_ordinal_subset_cardinal_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_ordinal_subset_cardinal_template <->
  forall c, hss_subset M c (rho 0) ->
    exists b, hcs_ordinal_le M b (rho 0) /\ hcs_equinumerous M c b.
Proof.
  change ((forall c, hs_formula_denote M (hs_extend M c rho) (subset (Var 0) (Var 1)) ->
    hs_formula_denote M (hs_extend M c rho)
      (Ex (And (Or (mem (Var 0) (Var 2)) (Eq (Var 0) (Var 2)))
        (hcs_equinumerous_formula (Var 1) (Var 0))))) <->
    forall c, hss_subset M c (rho 0) ->
      exists b, hcs_ordinal_le M b (rho 0) /\ hcs_equinumerous M c b).
  split.
  - intros H c Hc.
    specialize (H c (proj2 (hss_subset_denote M (hs_extend M c rho) (Var 0) (Var 1)) Hc)).
    apply (proj1 (hss_denote_ex M classic _ _)) in H as [b Hb].
    apply (proj1 (hss_denote_and M classic _ _ _)) in Hb as [Hb Hcb].
    exists b. split.
    + apply (proj1 (hss_denote_or M classic _ _ _)) in Hb. exact Hb.
    + apply (proj1 (hcs_equinumerous_formula_denote M classic _ _ _)) in Hcb. exact Hcb.
  - intros H c Hc.
    apply (proj1 (hss_subset_denote M _ _ _)) in Hc.
    destruct (H c Hc) as [b [Hb Hcb]].
    apply (proj2 (hss_denote_ex M classic _ _)). exists b.
    apply (proj2 (hss_denote_and M classic _ _ _)). split.
    + apply (proj2 (hss_denote_or M classic _ _ _)). exact Hb.
    + apply (proj2 (hcs_equinumerous_formula_denote M classic _ _ _)). exact Hcb.
Qed.

Theorem hcs_core_nat_subset_representative M (classic : h_classical) (HM : hs_model M) a c :
  hss_core_nat M a -> hss_subset M c a ->
  exists b, hss_core_nat M b /\ hcs_ordinal_le M b a /\ hcs_equinumerous M c b.
Proof.
  intros Ha Hca.
  assert (Hproperty : forall n, hss_core_nat M n ->
    hs_formula_denote M (hs_extend M n (fun _ => a)) hcs_ordinal_subset_cardinal_template).
  { apply (hss_core_nat_formula_induction M classic (hn_rank_core_laws classic)
      (hn_regularity_laws classic) HM hcs_ordinal_subset_cardinal_template (fun _ => a)
      hcs_ordinal_subset_cardinal_language).
    - intros e He He0.
      apply (proj2 (hcs_ordinal_subset_cardinal_denote M classic _)).
      cbn [hs_extend]. intros d Hde. exists e. split.
      + right. apply hs_model_reflexive, HM.
      + apply (hcs_equinumerous_of_equal M classic (hn_rank_core_laws classic)
          (hn_ordinal_trichotomy_laws classic) HM d e).
        * apply (hss_rank_core_subset_closed M classic HM d e); [|exact Hde].
          exact (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM e He).
        * apply (proj2 (hs_model_extensionality M classic HM d e)).
          intro z. split; [apply Hde|]. intro Hz. exfalso. exact (He0 z Hz).
    - intros n s Hn Hs Hns Hpn.
      pose proof (proj1 (hcs_ordinal_subset_cardinal_denote M classic _) Hpn) as IH.
      cbn [hs_extend] in IH.
      apply (proj2 (hcs_ordinal_subset_cardinal_denote M classic _)).
      cbn [hs_extend]. intros d Hds.
      pose proof (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM s Hs) as Hscore.
      pose proof (hss_rank_core_subset_closed M classic HM d s Hscore Hds) as Hdcore.
      assert (Hcase : hs_membership M n d \/ ~ hs_membership M n d) by (apply classic; tauto).
      destruct Hcase as [Hnd|Hnd].
      + destruct (hcs_remove_core_exists M classic HM d n Hdcore) as [r [Hr Hremove]].
        assert (Hrn : hss_subset M r n).
        { intros z Hz. destruct (proj1 (Hremove z) Hz) as [Hzd Hzn].
          destruct (proj1 (Hns z) (Hds z Hzd)); [contradiction|assumption]. }
        destruct (IH r Hrn) as [b [Hbn Erb]].
        pose proof (hcs_core_nat_below M classic HM b n Hn Hbn) as Hb.
        pose proof (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM b Hb) as Hbcore.
        destruct (hss_core_nat_successor_exists M classic (hn_rank_core_laws classic) HM b Hb)
          as [t [Hbt Ht]].
        pose proof (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM t Ht) as Htcore.
        exists t. split.
        * apply (hcs_core_nat_subset_le M classic HM t s Ht Hs).
          assert (Hbs : hs_membership M b s).
          { apply (proj2 (Hns b)). destruct Hbn; tauto. }
          intros z Hz. destruct (proj1 (Hbt z) Hz) as [Ezb|Hzb].
          -- exact (proj2 (hs_model_membership_congruent M classic HM z b s s Ezb
               (hs_model_reflexive M HM s)) Hbs).
          -- exact (proj1 (proj1 (proj1 Hs)) b Hbs z Hzb).
        * assert (Hrnd : hcs_adjoin M r n d).
          { intro z. split.
            - intro Hzd.
              assert (Heq : hs_equality M z n \/ ~ hs_equality M z n) by (apply classic; tauto).
              destruct Heq as [Ezn|Hzn]; [now right|].
              left. apply (proj2 (Hremove z)). auto.
            - intros [Hzr|Ezn].
              + exact (proj1 (proj1 (Hremove z) Hzr)).
              + exact (proj2 (hs_model_membership_congruent M classic HM z n d d Ezn
                  (hs_model_reflexive M HM d)) Hnd). }
          apply (hcs_fresh_adjoin_equinumerous M classic (hn_rank_core_laws classic)
            (hn_ordinal_trichotomy_laws classic) HM r b n b d t Hdcore Htcore).
          -- intro Hnr. exact (proj2 (proj1 (Hremove n) Hnr) (hs_model_reflexive M HM n)).
          -- exact (hcs_core_no_self M classic (hn_rank_core_laws classic)
               (hn_ordinal_trichotomy_laws classic) (hn_regularity_laws classic) HM b Hbcore).
          -- exact Hrnd.
          -- exact (hcs_ordinal_successor_adjoin M b t Hbt).
          -- exact Erb.
      + assert (Hdn : hss_subset M d n).
        { intros z Hzd. destruct (proj1 (Hns z) (Hds z Hzd)) as [Ezn|Hzn]; [|exact Hzn].
          exfalso. apply Hnd.
          exact (proj1 (hs_model_membership_congruent M classic HM z n d d Ezn
            (hs_model_reflexive M HM d)) Hzd). }
        destruct (IH d Hdn) as [b [Hbn Edb]]. exists b. split; [|exact Edb].
        left. apply (proj2 (Hns b)). destruct Hbn; tauto. }
  destruct ((proj1 (hcs_ordinal_subset_cardinal_denote M classic _)) (Hproperty a Ha) c Hca)
    as [b [Hba Ecb]].
  exists b. split; [exact (hcs_core_nat_below M classic HM b a Ha Hba)|auto].
Qed.

Theorem hcs_core_nat_downward_representative M (classic : h_classical) (HM : hs_model M) a n :
  hss_rank_core M a -> hss_core_nat M n -> hcs_order M a n ->
  exists b, hss_core_nat M b /\ hcs_ordinal_le M b n /\ hcs_equinumerous M a b.
Proof.
  intros Ha Hn [c [Hcn Eac]].
  destruct (hcs_core_nat_subset_representative M classic HM n c Hn Hcn)
    as [b [Hb [Hbn Ecb]]].
  exists b. split; [exact Hb|]. split; [exact Hbn|].
  apply (hcs_equinumerous_transitive M classic (hn_rank_core_laws classic)
    (hn_ordinal_trichotomy_laws classic) HM a c b Ha); [|exact Eac|exact Ecb].
  exact (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM b Hb).
Qed.

Theorem hcs_core_nat_successor_iff M (classic : h_classical) (HM : hs_model M) a b :
  hss_core_nat M a -> hss_core_nat M b ->
  (hcs_successor M a b <-> hss_successor M a b).
Proof.
  intros Ha Hb. split.
  - intro Hab.
    destruct (hss_core_nat_successor_exists M classic (hn_rank_core_laws classic) HM a Ha)
      as [c [Hac Hc]].
    assert (Ebc : hs_equality M b c).
    { apply (hcs_core_nat_cardinal_rigid M classic HM b c Hb Hc).
      apply (hcs_successor_functional M classic (hn_rank_core_laws classic)
        (hn_ordinal_trichotomy_laws classic) HM a b c).
      - exact (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM a Ha).
      - exact (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM b Hb).
      - exact (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM c Hc).
      - exact Hab.
      - exact (hcs_core_nat_successor_cardinal M classic HM a c Hc Hac). }
    intro z. rewrite (hs_model_membership_congruent M classic HM z z b c
      (hs_model_reflexive M HM z) Ebc). apply Hac.
  - exact (hcs_core_nat_successor_cardinal M classic HM a b Hb).
Qed.

Print Assumptions hcs_core_nat_cardinal_rigid.
Print Assumptions hcs_core_nat_equinumerous_iff.
Print Assumptions hcs_core_nat_order_iff.
Print Assumptions hcs_core_nat_subset_representative.
Print Assumptions hcs_core_nat_downward_representative.
Print Assumptions hcs_core_nat_successor_iff.
