(** Exact full-NAT graphs agree with the core-cardinal operations whenever
    all their displayed arguments lie in the intersection natural cut.
    The induction predicates below are actual H formulas with an actual
    natural output bound; no external cut predicate enters Separation. *)
From Stdlib Require Import Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation
  HInterpretation HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidScopedSemantics HSetoidRankCore HSetoidFiniteRank HSetoidCoreInduction
  HSetoidCardinalSets HSetoidCardinalRelations HSetoidCardinalEquivalence
  HSetoidFiniteSets HSetoidCardinalOperations HSetoidCardinalBijections
  HSetoidCardinalAlgebra HSetoidCardinalOrder HSetoidCardinalMonotone
  HOrdinalCardinalComparison HCardinalRecurrenceEquivalences
  HNativeLaws HFullNatGraphs HFullNatGraphLaws.
Import ListNotations.
Unset Implicit Arguments.

Definition hcf_add_formula a b c tag0 tag1 :=
  h_instance hcs_addition_template [a;b;c;tag0;tag1].
Definition hcf_mul_formula a b c := h_instance hcs_multiplication_template [a;b;c].
Definition hcf_exp_formula a b := h_instance hcs_exponent_template [a;b].

Theorem hcf_add_formula_denote M (classic : h_classical) rho a b c t0 t1 :
  hs_formula_denote M rho (hcf_add_formula a b c t0 t1) <->
  hcs_addition M (hs_term_denote M rho t0) (hs_term_denote M rho t1)
    (hs_term_denote M rho a) (hs_term_denote M rho b) (hs_term_denote M rho c).
Proof.
  unfold hcf_add_formula. rewrite hss_instance_denote, (hcs_addition_template_denote M classic).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.
Theorem hcf_mul_formula_denote M (classic : h_classical) rho a b c :
  hs_formula_denote M rho (hcf_mul_formula a b c) <->
  hcs_multiplication M (hs_term_denote M rho a) (hs_term_denote M rho b) (hs_term_denote M rho c).
Proof.
  unfold hcf_mul_formula. rewrite hss_instance_denote, (hcs_multiplication_template_denote M classic).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.
Theorem hcf_exp_formula_denote M (classic : h_classical) rho a b :
  hs_formula_denote M rho (hcf_exp_formula a b) <->
  hcs_exponent M (hs_term_denote M rho a) (hs_term_denote M rho b).
Proof.
  unfold hcf_exp_formula. rewrite hss_instance_denote, (hcs_exponent_template_denote M classic).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Definition hfg_add_comparison_template :=
  All (Imp (Or (mem (Var 0) (Var 3)) (Eq (Var 0) (Var 3)))
    (Iff (h_full_nat_add_formula (Var 2) (Var 1) (Var 0))
      (hcf_add_formula (Var 2) (Var 1) (Var 0) (Var 4) (Var 5)))).
Definition hfg_mul_comparison_template :=
  All (Imp (Or (mem (Var 0) (Var 3)) (Eq (Var 0) (Var 3)))
    (Iff (h_full_nat_mul_formula (Var 2) (Var 1) (Var 0))
      (hcf_mul_formula (Var 2) (Var 1) (Var 0)))).
Definition hfg_exp_comparison_template :=
  All (Imp (Or (mem (Var 0) (Var 2)) (Eq (Var 0) (Var 2)))
    (Iff (h_full_nat_exp_formula (Var 1) (Var 0))
      (hcf_exp_formula (Var 1) (Var 0)))).

Theorem hfg_add_comparison_language : formula_wf TH hfg_add_comparison_template = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hfg_mul_comparison_language : formula_wf TH hfg_mul_comparison_template = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hfg_exp_comparison_language : formula_wf TH hfg_exp_comparison_template = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque h_full_nat_add_formula h_full_nat_mul_formula h_full_nat_exp_formula
  hcf_add_formula hcf_mul_formula hcf_exp_formula hfg_add hfg_mul hfg_exp
  hcs_addition hcs_multiplication hcs_exponent.

Theorem hfg_add_comparison_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hfg_add_comparison_template <->
  forall c, hcs_ordinal_le M c (rho 2) ->
    (hfg_add M (rho 1) (rho 0) c <-> hcs_addition M (rho 3) (rho 4) (rho 1) (rho 0) c).
Proof.
  unfold hfg_add_comparison_template. rewrite hss_denote_all.
  setoid_rewrite hss_denote_imp. setoid_rewrite (hss_denote_or M classic).
  setoid_rewrite (hss_denote_iff M classic).
  setoid_rewrite (hfg_add_formula_denote M).
  setoid_rewrite (hcf_add_formula_denote M classic).
  cbn [hs_formula_denote hs_term_denote hs_extend mem hcs_ordinal_le]. reflexivity.
Qed.
Theorem hfg_mul_comparison_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hfg_mul_comparison_template <->
  forall c, hcs_ordinal_le M c (rho 2) ->
    (hfg_mul M (rho 1) (rho 0) c <-> hcs_multiplication M (rho 1) (rho 0) c).
Proof.
  unfold hfg_mul_comparison_template. rewrite hss_denote_all.
  setoid_rewrite hss_denote_imp. setoid_rewrite (hss_denote_or M classic).
  setoid_rewrite (hss_denote_iff M classic).
  setoid_rewrite (hfg_mul_formula_denote M).
  setoid_rewrite (hcf_mul_formula_denote M classic).
  cbn [hs_formula_denote hs_term_denote hs_extend mem hcs_ordinal_le]. reflexivity.
Qed.
Theorem hfg_exp_comparison_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hfg_exp_comparison_template <->
  forall c, hcs_ordinal_le M c (rho 1) ->
    (hfg_exp M (rho 0) c <-> hcs_exponent M (rho 0) c).
Proof.
  unfold hfg_exp_comparison_template. rewrite hss_denote_all.
  setoid_rewrite hss_denote_imp. setoid_rewrite (hss_denote_or M classic).
  setoid_rewrite (hss_denote_iff M classic).
  setoid_rewrite (hfg_exp_formula_denote M).
  setoid_rewrite (hcf_exp_formula_denote M classic).
  cbn [hs_formula_denote hs_term_denote hs_extend mem hcs_ordinal_le]. reflexivity.
Qed.

Theorem hfg_nat_core M (classic : h_classical) (HM : hs_model M) a :
  hss_core_nat M a -> hss_rank_core M a.
Proof. exact (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM a). Qed.
Theorem hfg_nat_subset M (classic : h_classical) (HM : hs_model M) a b :
  hss_nat M a -> hss_core_nat M b -> hss_subset M a b -> hss_core_nat M a.
Proof.
  intros Ha [Hb Hr] Hab. split; [exact Ha|]. intro n.
  exact (hss_rank_margin_subset_closed M classic (hn_rank_core_laws classic) HM n a b Hab (Hr n)).
Qed.
Theorem hfg_le_trans M (classic : h_classical) (HM : hs_model M) a b c :
  hss_core_nat M a -> hss_core_nat M b -> hss_core_nat M c ->
  hcs_ordinal_le M a b -> hcs_ordinal_le M b c -> hcs_ordinal_le M a c.
Proof.
  intros Ha Hb Hc Hab Hbc. apply (hcs_core_nat_subset_le M classic HM a c Ha Hc).
  exact (hss_subset_trans M a b c (hcs_ordinal_le_subset M classic HM a b Hb Hab)
    (hcs_ordinal_le_subset M classic HM b c Hc Hbc)).
Qed.

Theorem hfg_add_cardinal M (classic : h_classical) (cert : hfg_add_laws)
  (HM : hs_model M) tag0 tag1 a b c :
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> ~ hs_equality M tag0 tag1 ->
  hss_core_nat M a -> hss_core_nat M b -> hss_core_nat M c ->
  (hfg_add M a b c <-> hcs_addition M tag0 tag1 a b c).
Proof.
  intros Ht0 Ht1 Hneq Ha Hb Hc.
  pose proof (hfg_nat_core M classic HM a Ha) as Hacore.
  assert (Hind : forall n, hss_core_nat M n ->
    hs_formula_denote M (hs_extend M n (hs_slots M [a;c;tag0;tag1])) hfg_add_comparison_template).
  { apply (hss_core_nat_formula_induction M classic (hn_rank_core_laws classic) (hn_regularity_laws classic)
      HM hfg_add_comparison_template (hs_slots M [a;c;tag0;tag1]) hfg_add_comparison_language).
    - intros e He He0. apply (proj2 (hfg_add_comparison_denote M classic _)).
      cbn [hs_extend hs_slots nth]. intros d Hdc.
      pose proof (hcs_core_nat_below M classic HM d c Hc Hdc) as Hd.
      rewrite (hfg_add_zero M classic cert HM a e d (proj1 Ha) He0).
      rewrite (hcf_add_zero_iff M classic HM tag0 tag1 a e d Ht0 Ht1 Hneq Hacore
        (hfg_nat_core M classic HM e He) (hfg_nat_core M classic HM d Hd) He0).
      symmetry. exact (hcs_core_nat_equinumerous_iff M classic HM d a Hd Ha).
    - intros n s Hn Hs Hns Hpn.
      pose proof (hfg_nat_core M classic HM n Hn) as Hncore.
      pose proof (hfg_nat_core M classic HM s Hs) as Hscore.
      pose proof (proj1 (hfg_add_comparison_denote M classic _) Hpn) as IH.
      cbn [hs_extend hs_slots nth] in IH.
      apply (proj2 (hfg_add_comparison_denote M classic _)). cbn [hs_extend hs_slots nth].
      intros d Hdc. pose proof (hcs_core_nat_below M classic HM d c Hc Hdc) as Hd.
      pose proof (hfg_nat_core M classic HM d Hd) as Hdcore.
      pose proof (hcs_core_nat_successor_cardinal M classic HM n s Hs Hns) as Hsucc.
      rewrite (hfg_add_successor M classic cert HM a n s d Hns). split.
      + intros [r [Har Hrd]].
        pose proof (hss_successor_member M HM r d Hrd) as Hrdmem.
        pose proof (hss_core_nat_member M classic (hn_rank_core_laws classic) HM r d Hd Hrdmem) as Hr.
        assert (Hrc : hcs_ordinal_le M r c).
        { left. exact (hcs_member_below M classic HM r d c Hc Hrdmem Hdc). }
        apply (proj2 (hcf_add_successor_iff M classic HM tag0 tag1 a n s r d Ht0 Ht1 Hneq
          Hacore Hncore Hscore (hfg_nat_core M classic HM r Hr) Hdcore Hsucc (proj1 (IH r Hrc) Har))).
        exact (hcs_core_nat_successor_cardinal M classic HM r d Hd Hrd).
      + intro Had.
        destruct (hcs_addition_total M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic)
          HM tag0 tag1 a n Ht0 Ht1 Hacore Hncore) as [r [Hrcore Har]].
        assert (Hns_sub : hss_subset M n s).
        { intros z Hz. apply (proj2 (Hns z)). now right. }
        pose proof (hcs_addition_subset_order M classic HM tag0 tag1 a n s r d
          Ht0 Ht1 Hacore Hncore Hscore Hrcore Hdcore Hns_sub Har Had) as Hord.
        destruct (hcs_core_nat_downward_representative M classic HM r d Hrcore Hd Hord)
          as [q [Hq [Hqd Erq]]].
        pose proof (hfg_nat_core M classic HM q Hq) as Hqcore.
        assert (Haq : hcs_addition M tag0 tag1 a n q).
        { exact (hcs_addition_transport M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic)
            HM tag0 tag1 a a n n r q Ht0 Ht1 Hneq Hacore Hacore Hncore Hncore Hrcore Hqcore
            (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a Hacore)
            (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM n Hncore)
            Erq Har). }
        exists q. split.
        * apply (proj2 (IH q (hfg_le_trans M classic HM q d c Hq Hd Hc Hqd Hdc))), Haq.
        * apply (proj1 (hcs_core_nat_successor_iff M classic HM q d Hq Hd)).
          exact (proj1 (hcf_add_successor_iff M classic HM tag0 tag1 a n s q d Ht0 Ht1 Hneq
            Hacore Hncore Hscore Hqcore Hdcore Hsucc Haq) Had). }
  pose proof (proj1 (hfg_add_comparison_denote M classic _) (Hind b Hb)) as H.
  apply H. right. apply hs_model_reflexive, HM.
Qed.

Print Assumptions hfg_add_cardinal.

Theorem hfg_mul_cardinal M (classic : h_classical) (add_cert : hfg_add_laws)
  (mul_cert : hfg_mul_laws) (HM : hs_model M) tag0 tag1 a b c :
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> ~ hs_equality M tag0 tag1 ->
  hss_core_nat M a -> hss_core_nat M b -> hss_core_nat M c ->
  (hfg_mul M a b c <-> hcs_multiplication M a b c).
Proof.
  intros Ht0 Ht1 Hneq Ha Hb Hc.
  pose proof (hfg_nat_core M classic HM a Ha) as Hacore.
  assert (Hind : forall n, hss_core_nat M n ->
    hs_formula_denote M (hs_extend M n (hs_slots M [a;c])) hfg_mul_comparison_template).
  { apply (hss_core_nat_formula_induction M classic (hn_rank_core_laws classic) (hn_regularity_laws classic)
      HM hfg_mul_comparison_template (hs_slots M [a;c]) hfg_mul_comparison_language).
    - intros e He He0. apply (proj2 (hfg_mul_comparison_denote M classic _)).
      cbn [hs_extend hs_slots nth]. intros d Hdc.
      pose proof (hcs_core_nat_below M classic HM d c Hc Hdc) as Hd.
      rewrite (hfg_mul_zero M classic mul_cert HM a e d (proj1 Ha) He0).
      symmetry. exact (hcf_mul_zero_iff M classic HM tag0 tag1 a e d Ht0 Ht1 Hneq Hacore
        (hfg_nat_core M classic HM e He) (hfg_nat_core M classic HM d Hd) He0).
    - intros n s Hn Hs Hns Hpn.
      pose proof (hfg_nat_core M classic HM n Hn) as Hncore.
      pose proof (hfg_nat_core M classic HM s Hs) as Hscore.
      pose proof (proj1 (hfg_mul_comparison_denote M classic _) Hpn) as IH.
      cbn [hs_extend hs_slots nth] in IH.
      apply (proj2 (hfg_mul_comparison_denote M classic _)). cbn [hs_extend hs_slots nth].
      intros d Hdc. pose proof (hcs_core_nat_below M classic HM d c Hc Hdc) as Hd.
      pose proof (hfg_nat_core M classic HM d Hd) as Hdcore.
      pose proof (hcs_core_nat_successor_cardinal M classic HM n s Hs Hns) as Hsucc.
      rewrite (hfg_mul_successor M classic mul_cert HM a n s d Hns). split.
      + intros [r [Har Hrad]].
        pose proof (proj1 (hfg_add_naturals M classic HM r a d Hrad)) as Hrnat.
        pose proof (proj1 (hfg_add_bounds M classic add_cert HM r a d Hrad)) as Hrsub.
        pose proof (hfg_nat_subset M classic HM r d Hrnat Hd Hrsub) as Hr.
        pose proof (hcs_core_nat_subset_le M classic HM r d Hr Hd Hrsub) as Hrd.
        pose proof (hfg_le_trans M classic HM r d c Hr Hd Hc Hrd Hdc) as Hrc.
        apply (proj2 (hcf_mul_successor_iff M classic HM tag0 tag1 a n s r d Ht0 Ht1 Hneq
          Hacore Hncore Hscore (hfg_nat_core M classic HM r Hr) Hdcore Hsucc (proj1 (IH r Hrc) Har))).
        exact (proj1 (hfg_add_cardinal M classic add_cert HM tag0 tag1 r a d Ht0 Ht1 Hneq Hr Ha Hd) Hrad).
      + intro Had.
        destruct (hcs_multiplication_total M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic)
          HM a n Hacore Hncore) as [r [Hrcore Har]].
        assert (Hns_sub : hss_subset M n s).
        { intros z Hz. apply (proj2 (Hns z)). now right. }
        pose proof (hcs_multiplication_subset_order M classic HM a n s r d
          Hacore Hncore Hscore Hrcore Hdcore Hns_sub Har Had) as Hord.
        destruct (hcs_core_nat_downward_representative M classic HM r d Hrcore Hd Hord)
          as [q [Hq [Hqd Erq]]].
        pose proof (hfg_nat_core M classic HM q Hq) as Hqcore.
        assert (Haq : hcs_multiplication M a n q).
        { exact (hcs_multiplication_transport M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic)
            HM a a n n r q Hacore Hacore Hncore Hncore Hrcore Hqcore
            (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a Hacore)
            (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM n Hncore)
            Erq Har). }
        exists q. split.
        * apply (proj2 (IH q (hfg_le_trans M classic HM q d c Hq Hd Hc Hqd Hdc))), Haq.
        * apply (proj2 (hfg_add_cardinal M classic add_cert HM tag0 tag1 q a d Ht0 Ht1 Hneq Hq Ha Hd)).
          exact (proj1 (hcf_mul_successor_iff M classic HM tag0 tag1 a n s q d Ht0 Ht1 Hneq
            Hacore Hncore Hscore Hqcore Hdcore Hsucc Haq) Had). }
  pose proof (proj1 (hfg_mul_comparison_denote M classic _) (Hind b Hb)) as H.
  apply H. right. apply hs_model_reflexive, HM.
Qed.

Theorem hfg_one_at_empty M (classic : h_classical) (HM : hs_model M) e c :
  hss_empty M e -> (hfg_one M c <-> hss_successor M e c).
Proof.
  intro He. rewrite (hfg_one_adequate M classic c). split.
  - intros [z [Hz Hzc]].
    assert (Eze : hs_equality M z e).
    { apply (proj2 (hs_model_extensionality M classic HM z e)). intro w.
      split; intro Hw; exfalso; [exact (Hz w Hw)|exact (He w Hw)]. }
    intro w. rewrite (Hzc w).
    rewrite (hs_model_equality_congruent M HM w w z e (hs_model_reflexive M HM w) Eze),
      (hs_model_membership_congruent M classic HM w w z e (hs_model_reflexive M HM w) Eze).
    reflexivity.
  - intro Hec. exists e. auto.
Qed.

Theorem hfg_exp_cardinal M (classic : h_classical) (add_cert : hfg_add_laws)
  (exp_cert : hfg_exp_laws) (HM : hs_model M) tag0 tag1 b c :
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> ~ hs_equality M tag0 tag1 ->
  hss_core_nat M b -> hss_core_nat M c ->
  (hfg_exp M b c <-> hcs_exponent M b c).
Proof.
  intros Ht0 Ht1 Hneq Hb Hc.
  assert (Hind : forall n, hss_core_nat M n ->
    hs_formula_denote M (hs_extend M n (hs_slots M [c])) hfg_exp_comparison_template).
  { apply (hss_core_nat_formula_induction M classic (hn_rank_core_laws classic) (hn_regularity_laws classic)
      HM hfg_exp_comparison_template (hs_slots M [c]) hfg_exp_comparison_language).
    - intros e He He0. apply (proj2 (hfg_exp_comparison_denote M classic _)).
      cbn [hs_extend hs_slots nth]. intros d Hdc.
      pose proof (hcs_core_nat_below M classic HM d c Hc Hdc) as Hd.
      rewrite (hfg_exp_zero M classic exp_cert HM e d He0), (hfg_one_at_empty M classic HM e d He0).
      rewrite (hcf_exp_zero_iff M classic HM tag0 tag1 e d Ht0 Ht1 Hneq
        (hfg_nat_core M classic HM e He) (hfg_nat_core M classic HM d Hd) He0).
      symmetry. exact (hcs_core_nat_successor_iff M classic HM e d He Hd).
    - intros n s Hn Hs Hns Hpn.
      pose proof (hfg_nat_core M classic HM n Hn) as Hncore.
      pose proof (hfg_nat_core M classic HM s Hs) as Hscore.
      pose proof (proj1 (hfg_exp_comparison_denote M classic _) Hpn) as IH.
      cbn [hs_extend hs_slots nth] in IH.
      apply (proj2 (hfg_exp_comparison_denote M classic _)). cbn [hs_extend hs_slots nth].
      intros d Hdc. pose proof (hcs_core_nat_below M classic HM d c Hc Hdc) as Hd.
      pose proof (hfg_nat_core M classic HM d Hd) as Hdcore.
      pose proof (hcs_core_nat_successor_cardinal M classic HM n s Hs Hns) as Hsucc.
      rewrite (hfg_exp_successor M classic exp_cert HM n s d Hns). split.
      + intros [r [Hnr Hrrd]].
        pose proof (proj1 (hfg_add_naturals M classic HM r r d Hrrd)) as Hrnat.
        pose proof (proj1 (hfg_add_bounds M classic add_cert HM r r d Hrrd)) as Hrsub.
        pose proof (hfg_nat_subset M classic HM r d Hrnat Hd Hrsub) as Hr.
        pose proof (hcs_core_nat_subset_le M classic HM r d Hr Hd Hrsub) as Hrd.
        pose proof (hfg_le_trans M classic HM r d c Hr Hd Hc Hrd Hdc) as Hrc.
        apply (proj2 (hcf_exp_successor_iff M classic HM tag0 tag1 n s r d Ht0 Ht1 Hneq
          Hncore Hscore (hfg_nat_core M classic HM r Hr) Hdcore Hsucc (proj1 (IH r Hrc) Hnr))).
        exact (proj1 (hfg_add_cardinal M classic add_cert HM tag0 tag1 r r d Ht0 Ht1 Hneq Hr Hr Hd) Hrrd).
      + intro Hsd.
        destruct (hcs_exponent_total M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic)
          HM n Hncore) as [r [Hrcore Hnr]].
        assert (Hns_sub : hss_subset M n s).
        { intros z Hz. apply (proj2 (Hns z)). now right. }
        pose proof (hcs_exponent_subset_order M classic HM n s r d
          Hncore Hscore Hrcore Hdcore Hns_sub Hnr Hsd) as Hord.
        destruct (hcs_core_nat_downward_representative M classic HM r d Hrcore Hd Hord)
          as [q [Hq [Hqd Erq]]].
        pose proof (hfg_nat_core M classic HM q Hq) as Hqcore.
        assert (Hnq : hcs_exponent M n q).
        { exact (hcs_exponent_transport M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic)
            HM n n r q Hncore Hncore Hrcore Hqcore
            (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM n Hncore)
            Erq Hnr). }
        exists q. split.
        * apply (proj2 (IH q (hfg_le_trans M classic HM q d c Hq Hd Hc Hqd Hdc))), Hnq.
        * apply (proj2 (hfg_add_cardinal M classic add_cert HM tag0 tag1 q q d Ht0 Ht1 Hneq Hq Hq Hd)).
          exact (proj1 (hcf_exp_successor_iff M classic HM tag0 tag1 n s q d Ht0 Ht1 Hneq
            Hncore Hscore Hqcore Hdcore Hsucc Hnq) Hsd). }
  pose proof (proj1 (hfg_exp_comparison_denote M classic _) (Hind b Hb)) as H.
  apply H. right. apply hs_model_reflexive, HM.
Qed.

Print Assumptions hfg_mul_cardinal.
Print Assumptions hfg_exp_cardinal.
