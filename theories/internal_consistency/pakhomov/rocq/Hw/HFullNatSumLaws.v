(** The ordinary partial-arithmetic laws on the actual natural ordinals.
    All arithmetic relations are the fixed full-NAT H formulas. *)
From Hw Require Import HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore HSetoidCardinalSets
  HNativeLaws HStandardNumerals HFullNatGraphs HFullNatGraphLaws
  HFullNatAdditionAlgebra HFullNatAdditionDomain HFullNatProper
  HFullNatFunctionality HFullNatStructure EARelationalSemantics SumArithmeticLaws.
Unset Implicit Arguments.
Local Opaque hfg_add hfg_mul hfg_exp hs_formula_denote.

Theorem hfs_basic_laws M (classic : h_classical) (HM : hs_model M)
    (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws)
    (exp_cert : hfg_exp_laws) anchor Hanchor :
  sum_basic_laws (hfs_natural_structure M anchor Hanchor).
Proof.
  constructor.
  - intros [a Ha]. exact (hs_model_reflexive M HM a).
  - intros [a Ha] [b Hb]. exact (hs_model_symmetric M HM a b).
  - intros [a Ha] [b Hb] [c Hc]. exact (hs_model_transitive M HM a b c).
  - destruct (hsn_empty_exists M classic HM) as [z Hz].
    exists (exist _ z (hsn_empty_natural M classic HM z Hz)). exact Hz.
  - intros [a Ha] [b Hb] Eab. split; intro H0.
    + exact (hsn_numeral_proper M classic HM 0 a b Eab H0).
    + exact (hsn_numeral_proper M classic HM 0 b a (hs_model_symmetric M HM a b Eab) H0).
  - intros [|f] [a Ha] [a' Ha'] [b Hb] [b' Hb'] Eaa Ebb;
      cbn [er_unary er_successor er_exponent er_equality hfs_natural_structure proj1_sig] in *.
    + split; intro Hs.
      * exact (hsn_successor_proper M classic HM a a' b b' Eaa Ebb Hs).
      * exact (hsn_successor_proper M classic HM a' a b' b
          (hs_model_symmetric M HM a a' Eaa) (hs_model_symmetric M HM b b' Ebb) Hs).
    + exact (hfg_exp_proper M classic HM a a' b b' Eaa Ebb).
  - intros [|f] [a Ha] [a' Ha'] [b Hb] [b' Hb'] [c Hc] [c' Hc'] Eaa Ebb Ecc;
      cbn [er_binary er_addition er_multiplication er_equality hfs_natural_structure proj1_sig] in *.
    + exact (hfa_add_proper M classic HM a a' b b' c c' Eaa Ebb Ecc).
    + exact (hfg_mul_proper M classic HM a a' b b' c c' Eaa Ebb Ecc).
  - intros [a Ha] [a' Ha'] [b Hb] [b' Hb'] Eaa Ebb.
    exact (hfd_le_proper M classic HM a a' b b' Eaa Ebb).
  - intros [|f] [a Ha] [b Hb] [c Hc].
    + exact (hss_successor_unique M classic HM a b c).
    + exact (hfm_exp_functional M classic HM add_cert exp_cert a b c).
  - intros [|f] [a Ha] [b Hb] [c Hc] [d Hd].
    + exact (hfa_add_functional M classic HM add_cert a b c d).
    + exact (hfm_mul_functional M classic HM add_cert mul_cert a b c d).
  - intros [a Ha]. exact (hfd_le_refl M HM a).
  - intros [a Ha] [b Hb] [c Hc]. exact (hfd_le_trans M classic HM a b c Hc).
  - intros [a Ha] [b Hb]. exact (hfd_le_antisymmetric M classic HM a b Ha).
  - intros [a Ha] [b Hb].
    destruct (hss_ordinal_trichotomy M classic (hn_ordinal_trichotomy_laws classic) HM a b
      (proj1 Ha) (proj1 Hb)) as [Hab|[Eab|Hba]].
    + left. left. exact Hab.
    + left. right. exact Eab.
    + right. left. exact Hba.
  - intros [z Hz] [a Ha] Hz0. exact (hfd_zero_le M classic HM z a Hz0 Ha).
  - intros [a Ha] [z Hz]. exact (hfd_le_zero M classic HM a z).
  - intros [a Ha] [b Hb] Hs. left. exact (hss_successor_member M HM a b Hs).
  - intros [a Ha] [b Hb] Hs Hba. apply (hsn_no_self M classic HM b).
    exact (hfd_le_member M classic HM b a b Hb Hba (hss_successor_member M HM a b Hs)).
  - intros [a Ha] [b Hb] [c Hc]. exact (hfd_successor_order M classic HM a b c).
  - intros [b Hb] Hnot0.
    destruct (proj2 Hb b (or_intror (hs_model_reflexive M HM b))) as [[a [Ha Hab]]|Hz].
    + exists (exist _ a (hss_nat_member M classic HM b a Hb (hss_successor_member M HM a b Hab))).
      exact Hab.
    + exact (False_rect _ (Hnot0 Hz)).
  - intros [a Ha] [b Hb] Hab Hneq.
    destruct Hab as [Hab|Eab]; [|exact (False_rect _ (Hneq Eab))].
    destruct (hfd_successor_below M classic HM a b Ha Hb Hab) as [s [Has Hsb]].
    exists (exist _ s (hss_nat_successor M classic HM a s Ha Has)). exact (conj Has Hsb).
Qed.

Theorem hfs_add_laws M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) anchor Hanchor :
  sum_add_laws (hfs_natural_structure M anchor Hanchor).
Proof.
  constructor.
  - intros [a Ha] [z Hz] [c Hc] Hz0. exact (hfg_add_zero M classic cert HM a z c Ha Hz0).
  - intros [a Ha] [b Hb] [c Hc]. exact (hfa_add_commutative M classic HM cert a b c).
  - intros [a Ha] [b Hb] [c Hc] [z Hz]. split.
    + intros [[x Hx] [Hab Hxz]].
      destruct (proj1 (hfd_add_associative_exists M classic HM cert a b c z)
        (ex_intro _ x (conj Hab Hxz))) as [y [Hby Hay]].
      exists (exist _ y (proj2 (proj2 (hfg_add_naturals M classic HM b c y Hby)))).
      exact (conj Hby Hay).
    + intros [[y Hy] [Hby Hay]].
      destruct (proj2 (hfd_add_associative_exists M classic HM cert a b c z)
        (ex_intro _ y (conj Hby Hay))) as [x [Hab Hxz]].
      exists (exist _ x (proj2 (proj2 (hfg_add_naturals M classic HM a b x Hab)))).
      exact (conj Hab Hxz).
  - intros [a Ha] [b Hb] [c Hc]. exact (hfd_add_bounds M classic HM cert a b c).
  - intros [a Ha] [b Hb] [c Hc] [e He]. exact (hfd_add_right_cancel M classic HM cert a b c e).
  - intros [a Ha] [b Hb] [c Hc] [e He] [v Hv]. exact (hfd_add_right_order M classic HM cert a b c e v).
  - intros [a Ha] [c Hc] Hac.
    destruct (hfd_add_interval M classic HM cert a c Ha Hc Hac) as [b Hab].
    exists (exist _ b (proj1 (proj2 (hfg_add_naturals M classic HM a b c Hab)))). exact Hab.
  - intros [a Ha] [b Hb] [c Hc] [j Hj] Habc Hjb.
    destruct (hfd_add_right_decreasing M classic HM cert a b c j Habc Hjb) as [v [Hvc Hajv]].
    exists (exist _ v (proj2 (proj2 (hfg_add_naturals M classic HM a j v Hajv)))).
    exact (conj Hvc Hajv).
  - intros [a Ha] [n Hn] [b Hb] [c Hc] Hnb. split.
    + intro Habc.
      destruct (proj1 (hfg_add_successor M classic cert HM a n b c Hnb) Habc) as [r [Han Hrc]].
      exists (exist _ r (proj2 (proj2 (hfg_add_naturals M classic HM a n r Han)))). exact (conj Han Hrc).
    + intros [[r Hr] [Han Hrc]].
      apply (proj2 (hfg_add_successor M classic cert HM a n b c Hnb)). exists r. exact (conj Han Hrc).
Qed.

Theorem hfs_halving_law M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) anchor Hanchor :
  sum_halving_law (hfs_natural_structure M anchor Hanchor).
Proof.
  intros [a Ha]. destruct (hfd_add_halving M classic HM cert a Ha) as [u [v [Hsum Hhalves]]].
  destruct (hfg_add_naturals M classic HM u v a Hsum) as [Hu [Hv _]].
  exists (exist _ u Hu), (exist _ v Hv). exact (conj Hsum Hhalves).
Qed.

Print Assumptions hfs_basic_laws.
Print Assumptions hfs_add_laws.
Print Assumptions hfs_halving_law.
