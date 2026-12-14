(** Bounds and exact exponentiation laws on the full natural-ordinal domain.
    Every induction below has a concrete first-order formula witness. *)
From Stdlib Require Import Bool.Bool Lists.List.
From Hw Require Import Syntax Theories HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidCardinalSets HNativeLaws HStandardNumerals HFullNatInduction
  HFullNatGraphs HFullNatGraphLaws HFullNatFunctionality HFullNatAdditionAlgebra
  HFullNatStructure EARelationalSemantics SumArithmeticLaws.
Unset Implicit Arguments.

Theorem hfm_nat_subset_le M (classic : h_classical) (HM : hs_model M) a b :
  hss_nat M a -> hss_nat M b -> hss_subset M a b -> hfa_le M a b.
Proof.
  intros Ha Hb Hsub.
  destruct (hss_ordinal_trichotomy M classic (hn_ordinal_trichotomy_laws classic) HM a b
    (proj1 Ha) (proj1 Hb)) as [Hab|[Eab|Hba]]; [now left|now right|].
  exfalso. exact (hsn_no_self M classic HM b (Hsub b Hba)).
Qed.
Theorem hfm_le_subset M (classic : h_classical) (HM : hs_model M) a b :
  hss_nat M b -> hfa_le M a b -> hss_subset M a b.
Proof.
  intros Hb [Hab|Eab].
  - exact (proj1 (proj1 Hb) a Hab).
  - intros z Hz. exact (proj1 (hs_model_membership_congruent M classic HM z z a b
      (hs_model_reflexive M HM z) Eab) Hz).
Qed.
Theorem hfm_le_member M (classic : h_classical) (HM : hs_model M) a b c :
  hss_nat M c -> hfa_le M a b -> hs_membership M b c -> hs_membership M a c.
Proof.
  intros Hc [Hab|Eab] Hbc.
  - exact (proj1 (proj1 Hc) b Hbc a Hab).
  - exact (proj2 (hs_model_membership_congruent M classic HM a b c c Eab
      (hs_model_reflexive M HM c)) Hbc).
Qed.

Theorem hfm_add_positive_right M (classic : h_classical) (HM : hs_model M)
  (cert : hfg_add_laws) a b c :
  hfg_add M a b c -> ~ hss_empty M b -> hs_membership M a c.
Proof.
  intros Hsum Hpositive.
  destruct (hfg_add_naturals M classic HM a b c Hsum) as [Ha [Hb Hc]].
  destruct (proj2 Hb b (or_intror (hs_model_reflexive M HM b))) as [[n [_ Hnb]]|Hb0];
    [|exact (False_rect _ (Hpositive Hb0))].
  destruct (proj1 (hfg_add_successor M classic cert HM a n b c Hnb) Hsum) as [r [Har Hrc]].
  pose proof (proj2 (proj2 (hfg_add_naturals M classic HM a n r Har))) as Hr.
  apply (hfm_le_member M classic HM a r c Hc).
  - exact (hfm_nat_subset_le M classic HM a r Ha Hr (proj1 (hfg_add_bounds M classic cert HM a n r Har))).
  - exact (hss_successor_member M HM r c Hrc).
Qed.

Theorem hfm_mul_nonzero_bound M (classic : h_classical) (HM : hs_model M)
  (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws) a b c :
  hfg_mul M a b c -> ~ hss_empty M b -> hfa_le M a c.
Proof.
  intros Hmul Hpositive.
  destruct (hfg_mul_naturals M classic HM a b c Hmul) as [Ha [Hb Hc]].
  destruct (proj2 Hb b (or_intror (hs_model_reflexive M HM b))) as [[n [_ Hnb]]|Hb0];
    [|exact (False_rect _ (Hpositive Hb0))].
  destruct (proj1 (hfg_mul_successor M classic mul_cert HM a n b c Hnb) Hmul) as [r [Hr Hsum]].
  exact (hfm_nat_subset_le M classic HM a c Ha Hc (proj2 (hfg_add_bounds M classic add_cert HM r a c Hsum))).
Qed.

Local Opaque hs_formula_denote hfg_exp h_full_nat_exp_formula h_full_nat_exp_template.

Definition hfm_exp_index_template :=
  All (All (Imp (successor (Var 2) (Var 1))
    (Imp (h_full_nat_exp_formula (Var 2) (Var 0)) (hfa_le_formula (Var 1) (Var 0))))).

Theorem hfm_exp_index_definable M (classic : h_classical) :
  hfn_definable M (fun n => forall b r, hss_successor M n b -> hfg_exp M n r -> hfa_le M b r).
Proof.
  exists hfm_exp_index_template, (fun _ => hs_default M). split.
  - unfold hfm_exp_index_template. cbn [formula_wf].
    rewrite hfm_exp_formula_language by reflexivity. reflexivity.
  - intro n. unfold hfm_exp_index_template.
    repeat first [progress setoid_rewrite (hfg_exp_formula_denote M)
      |progress setoid_rewrite (hss_successor_denote M classic)
      |progress setoid_rewrite (hfa_le_formula_denote M classic)
      |progress setoid_rewrite hss_denote_imp |progress setoid_rewrite hss_denote_all].
    cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hfm_exp_index_successor M (classic : h_classical) (HM : hs_model M)
  (add_cert : hfg_add_laws) (exp_cert : hfg_exp_laws) n b r :
  hss_successor M n b -> hfg_exp M n r -> hfa_le M b r.
Proof.
  assert (Hall : forall n, hss_nat M n -> forall b r,
    hss_successor M n b -> hfg_exp M n r -> hfa_le M b r).
  { apply (hfn_definable_induction M classic HM _ (hfm_exp_index_definable M classic)).
    - intros e He He0 b0 r0 Heb Her.
      destruct (proj1 (hfg_one_adequate M classic r0)
        (proj1 (hfg_exp_zero M classic exp_cert HM e r0 He0) Her)) as [z [Hz0 Hzr]].
      right. apply (hss_successor_unique M classic HM e b0 r0 Heb).
      exact (hsn_successor_proper M classic HM z e r0 r0
        (hsn_numeral_unique M classic HM 0 z e Hz0 He0) (hs_model_reflexive M HM r0) Hzr).
    - intros p s Hp Hs Hps IH b0 r0 Hsb Hsr.
      destruct (proj1 (hfg_exp_successor M classic exp_cert HM p s r0 Hps) Hsr) as [q [Hpq Hqqr]].
      destruct (hfg_exp_naturals M classic HM p q Hpq) as [_ Hq].
      pose proof (proj2 (proj2 (hfg_add_naturals M classic HM q q r0 Hqqr))) as Hr.
      pose proof (IH s q Hps Hpq) as Hsq.
      assert (Hqpositive : ~ hss_empty M q).
      { intro Hq0. apply (Hq0 p). apply (hfm_le_subset M classic HM s q Hq Hsq).
        exact (hss_successor_member M HM p s Hps). }
      pose proof (hfm_add_positive_right M classic HM add_cert q q r0 Hqqr Hqpositive) as Hqr.
      pose proof (hfm_le_member M classic HM s q r0 Hr Hsq Hqr) as Hsmem.
      apply (hfm_nat_subset_le M classic HM b0 r0 (hss_nat_successor M classic HM s b0 Hs Hsb) Hr).
      intros z Hz. destruct (proj1 (Hsb z) Hz) as [Ezs|Hzs].
      + exact (proj2 (hs_model_membership_congruent M classic HM z s r0 r0 Ezs
          (hs_model_reflexive M HM r0)) Hsmem).
      + exact (proj1 (proj1 Hr) s Hsmem z Hzs). }
  intros Hnb Hnr. apply (Hall n); [|exact Hnb|exact Hnr].
  exact (proj1 (hfg_exp_naturals M classic HM n r Hnr)).
Qed.

Theorem hfs_exponent_laws M (classic : h_classical) (HM : hs_model M)
  (add_cert : hfg_add_laws) (exp_cert : hfg_exp_laws) anchor Hanchor :
  sum_exp_laws (hfs_natural_structure M anchor Hanchor).
Proof.
  constructor.
  - intros [b Hb] [c Hc] Hb0. cbn [er_exponent er_zero er_successor hfs_natural_structure proj1_sig] in *.
    rewrite (hfg_exp_zero M classic exp_cert HM b c Hb0), (hfg_one_adequate M classic c).
    split.
    + intros [z [Hz Hzc]]. exists (exist _ z (hsn_empty_natural M classic HM z Hz)). exact (conj Hz Hzc).
    + intros [[z Hz] [Hz0 Hzc]]. exists z. exact (conj Hz0 Hzc).
  - intros [n Hn] [b Hb] [c Hc] Hnb.
    cbn [er_exponent er_addition er_successor hfs_natural_structure proj1_sig] in *.
    rewrite (hfg_exp_successor M classic exp_cert HM n b c Hnb). split.
    + intros [r [Hnr Hrrc]].
      exists (exist _ r (proj2 (hfg_exp_naturals M classic HM n r Hnr))). exact (conj Hnr Hrrc).
    + intros [[r Hr] [Hnr Hrrc]]. exists r. exact (conj Hnr Hrrc).
  - intros [n Hn] [b Hb] [r Hr]. exact (hfm_exp_index_successor M classic HM add_cert exp_cert n b r).
Qed.

Print Assumptions hfm_mul_nonzero_bound.
Print Assumptions hfm_exp_index_successor.
Print Assumptions hfs_exponent_laws.
