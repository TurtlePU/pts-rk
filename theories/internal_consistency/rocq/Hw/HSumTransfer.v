(** Formula transfer for the bounded pair interpretation.
    The arithmetic boundary consists of atomic SUM equivalences and the two
    explicit subpair properties of the exact full-NAT addition graph. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation HInterpretation EAInterpretation
  HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore
  HFullNatGraphs HFullNatGraphLaws HStandardNumerals HMarginDecomposition
  HSmallDomain HFiniteMarginSemantics HModelCompleteness SumInterpretation.
Unset Implicit Arguments.
Local Open Scope nat_scope.
Local Opaque hfg_add h_full_nat_exp_template h_full_nat_add_template h_full_nat_mul_template.

Definition hst_le M a b := hs_membership M a b \/ hs_equality M a b.
Definition hst_pair_valuation M (D : hs_carrier M -> Prop) rho tau :=
  forall i, D (tau (2*i)) /\ D (tau (S (2*i))) /\
    hfg_add M (tau (2*i)) (tau (S (2*i))) (rho i).

Record hst_subpair_laws M : Prop := {
  hst_subpair_exists : forall a b c u v, hfg_add M a b c ->
    hst_le M u a -> hst_le M v b ->
    exists w, hst_le M w c /\ hfg_add M u v w;
  hst_subpair_coverage : forall a b c w, hfg_add M a b c -> hst_le M w c ->
    exists u v, hst_le M u a /\ hst_le M v b /\ hfg_add M u v w
}.

Definition hst_atomic_agreement M (D : hs_carrier M -> Prop) : Prop :=
  forall p rho tau,
  (match p with Imp _ _ | Not _ | All _ => false | _ => true end) = true ->
  formula_wf TPred p = true -> hst_pair_valuation M D rho tau ->
  (hfm_denote M (hsd_interpretation 0) (hss_nat M) rho p <->
    hfm_denote M (hsd_interpretation 0) D tau (sum_matrix p)).

Definition hst_natural_atomic_agreement M := hst_atomic_agreement M (hss_nat M).

Theorem hst_pair_extend M D rho tau x u v :
  hst_pair_valuation M D rho tau -> D u -> D v -> hfg_add M u v x ->
  hst_pair_valuation M D (hs_extend M x rho) (hs_extend M u (hs_extend M v tau)).
Proof.
  intros Hpair Hu Hv Hsum [|i].
  - cbn [hs_extend]. auto.
  - replace (2*S i) with (S (S (2*i))) by lia.
    cbn [hs_extend]. exact (Hpair i).
Qed.

Theorem hst_pair_domain M D rho tau : hst_pair_valuation M D rho tau -> forall i, D (tau i).
Proof.
  intros Hpair i. pose (j := i / 2).
  assert (E : i = 2*j \/ i = S (2*j)).
  { pose proof (Nat.div_mod i 2 ltac:(lia)) as Hdiv.
    pose proof (Nat.mod_upper_bound i 2 ltac:(lia)) as Hmod. unfold j. lia. }
  destruct E as [E|E]; rewrite E;
    [exact (proj1 (Hpair j))|exact (proj1 (proj2 (Hpair j)))].
Qed.

Theorem hst_pair_natural M (classic : h_classical) (HM : hs_model M) D rho tau :
  hst_pair_valuation M D rho tau -> hst_pair_valuation M (hss_nat M) rho tau.
Proof.
  intros Hpair i. destruct (Hpair i) as [_ [_ Hsum]].
  destruct (hfg_add_naturals M classic HM _ _ _ Hsum) as [Ha [Hb Hc]]. auto.
Qed.

Theorem hst_pair_source_natural M (classic : h_classical) (HM : hs_model M) D rho tau :
  hst_pair_valuation M D rho tau -> forall i, hss_nat M (rho i).
Proof.
  intros Hpair i. exact (proj2 (proj2 (hfg_add_naturals M classic HM _ _ _ (proj2 (proj2 (Hpair i)))))).
Qed.

Theorem hst_order_denote M (classic : h_classical) D rho a b :
  hfm_denote M (hsd_interpretation 0) D rho (Rel2 0 a b) <->
  hst_le M (hs_term_denote M rho a) (hs_term_denote M rho b).
Proof. apply hfm_order_denote, classic. Qed.

Theorem hst_bounded_transfer M (classic : h_classical) (HM : hs_model M) D
    (Hdown : hfm_downward M D) (subpairs : hst_subpair_laws M)
    (atoms : hst_atomic_agreement M D) p :
  bounded p -> formula_wf TPred p = true -> forall rho tau,
  hst_pair_valuation M D rho tau ->
  (hfm_denote M (hsd_interpretation 0) (hss_nat M) rho p <->
    hfm_denote M (hsd_interpretation 0) D tau (sum_matrix p)).
Proof.
  intro Hb. induction Hb; intros Hw rho tau Hpair.
  1-4: apply atoms; [reflexivity|exact Hw|exact Hpair].
  - cbn [formula_wf] in Hw. cbn [sum_matrix hfm_denote].
    now rewrite (IHHb Hw rho tau Hpair).
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Hp Hq].
    cbn [sum_matrix hfm_denote]. now rewrite (IHHb1 Hp rho tau Hpair), (IHHb2 Hq rho tau Hpair).
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw.
    destruct Hw as [[[_ _] Ht] Hp].
    destruct (predicate_term_is_variable t Ht) as [j ->].
    destruct j as [|j]; [discriminate|].
    change ((forall x, hss_nat M x ->
      hfm_denote M (hsd_interpretation 0) (hss_nat M) (hs_extend M x rho)
        (Rel2 0 (Var 0) (Var (S j))) ->
      hfm_denote M (hsd_interpretation 0) (hss_nat M) (hs_extend M x rho) p) <->
      forall v, D v ->
        hfm_denote M (hsd_interpretation 0) D (hs_extend M v tau)
          (Rel2 0 (Var 0) (Var (2*S j))) ->
        forall u, D u ->
          hfm_denote M (hsd_interpretation 0) D (hs_extend M u (hs_extend M v tau))
            (Rel2 0 (Var 0) (Var (2*S j))) ->
          hfm_denote M (hsd_interpretation 0) D (hs_extend M u (hs_extend M v tau)) (sum_matrix p)).
    destruct (Hpair j) as [HDa [HDb Hsum]].
    split.
    + intros Hall v Hv Hvb u Hu Hua.
      apply (proj1 (hst_order_denote M classic D _ (Var 0) (Var (2*S j)))) in Hvb.
      apply (proj1 (hst_order_denote M classic D _ (Var 0) (Var (2*S j)))) in Hua.
      replace (2*S j) with (S (S (2*j))) in Hvb, Hua by lia.
      cbn [hs_term_denote hs_extend] in Hvb, Hua.
      destruct (hst_subpair_exists M subpairs (tau (2*j)) (tau (S (2*j))) (rho j) u v Hsum Hua Hvb)
        as [w [Hwc Huv]].
      apply (proj1 (IHHb Hp (hs_extend M w rho) (hs_extend M u (hs_extend M v tau))
        (hst_pair_extend M D rho tau w u v Hpair Hu Hv Huv))).
      apply (Hall w (proj2 (proj2 (hfg_add_naturals M classic HM u v w Huv)))).
      apply (proj2 (hst_order_denote M classic (hss_nat M) _ (Var 0) (Var (S j)))). exact Hwc.
    + intros Hall w Hw Hwc.
      apply (proj1 (hst_order_denote M classic (hss_nat M) _ (Var 0) (Var (S j)))) in Hwc.
      destruct (hst_subpair_coverage M subpairs (tau (2*j)) (tau (S (2*j))) (rho j) w Hsum Hwc)
        as [u [v [Hua [Hvb Huv]]]].
      assert (Hu : D u) by (exact (Hdown u (tau (2*j)) HDa Hua)).
      assert (Hv : D v) by (exact (Hdown v (tau (S (2*j))) HDb Hvb)).
      apply (proj2 (IHHb Hp (hs_extend M w rho) (hs_extend M u (hs_extend M v tau))
        (hst_pair_extend M D rho tau w u v Hpair Hu Hv Huv))).
      apply (Hall v Hv).
      * apply (proj2 (hst_order_denote M classic D _ (Var 0) (Var (2*S j)))).
        replace (2*S j) with (S (S (2*j))) by lia. exact Hvb.
      * exact Hu.
      * apply (proj2 (hst_order_denote M classic D _ (Var 0) (Var (2*S j)))).
        replace (2*S j) with (S (S (2*j))) by lia. exact Hua.
Qed.

Theorem hst_natural_downward M (classic : h_classical) (HM : hs_model M) :
  hfm_downward M (hss_nat M).
Proof.
  intros a b Hb [Hab|Eab].
  - exact (hss_nat_member M classic HM b a Hb Hab).
  - exact (hss_nat_proper M classic HM b a (hs_model_symmetric M HM a b Eab) Hb).
Qed.

Theorem hst_atomic_downward M (classic : h_classical) (HM : hs_model M) D :
  hfm_downward M D -> hst_natural_atomic_agreement M -> hst_atomic_agreement M D.
Proof.
  intros Hdown Hatoms p rho tau Hatom Hw Hpair.
  pose proof (hst_pair_natural M classic HM D rho tau Hpair) as Hnatpair.
  transitivity (hfm_denote M (hsd_interpretation 0) (hss_nat M) tau (sum_matrix p)).
  - exact (Hatoms p rho tau Hatom Hw Hnatpair).
  - pose proof (sum_matrix_delta0 p) as Hdelta.
    apply delta0b_correct in Hdelta as [Hwf Hbounded].
    pose proof (hfm_bounded_absolute M classic h_full_nat_exp_template h_full_nat_add_template
      h_full_nat_mul_template (hss_nat M) (sum_matrix p)
      (hst_natural_downward M classic HM) Hbounded Hwf tau
      (hst_pair_domain M (hss_nat M) rho tau Hnatpair)) as Hnat.
    pose proof (hfm_bounded_absolute M classic h_full_nat_exp_template h_full_nat_add_template
      h_full_nat_mul_template D (sum_matrix p) Hdown Hbounded Hwf tau
      (hst_pair_domain M D rho tau Hpair)) as HD.
    unfold hsd_interpretation. tauto.
Qed.

Theorem hst_pi1_forward M (classic : h_classical) (HM : hs_model M) D
    (Hdown : hfm_downward M D) (subpairs : hst_subpair_laws M)
    (atoms : hst_atomic_agreement M D)
    (decompose : forall x, hss_nat M x -> exists u v, D u /\ D v /\ hfg_add M u v x) p :
  pi1_matrixb p = true -> formula_wf TPred p = true -> forall rho tau,
  hst_pair_valuation M D rho tau ->
  hfm_denote M (hsd_interpretation 0) D tau (sum_translation p) ->
  hfm_denote M (hsd_interpretation 0) (hss_nat M) rho p.
Proof.
  revert p. fix IH 1. intros p Hp Hw rho tau Hpair Hsource.
  rewrite sum_translation_unfold in Hsource.
  destruct (boundedb p) eqn:Hb.
  - exact (proj2 (hst_bounded_transfer M classic HM D Hdown subpairs atoms p
      (boundedb_sound p Hb) Hw rho tau Hpair) Hsource).
  - assert (Hnext : match p with All q => pi1_matrixb q | _ => false end = true).
    { rewrite sum_pi1_matrixb_unfold, Hb in Hp. exact Hp. }
    destruct p as [a b|r a|r a b|r a b c|p q|p|p]; try discriminate.
    change (forall x, hss_nat M x ->
      hfm_denote M (hsd_interpretation 0) (hss_nat M) (hs_extend M x rho) p).
    intros x Hx. destruct (decompose x Hx) as [u [v [Hu [Hv Huv]]]].
    apply (IH p Hnext Hw (hs_extend M x rho) (hs_extend M u (hs_extend M v tau))
      (hst_pair_extend M D rho tau x u v Hpair Hu Hv Huv)).
    exact (Hsource v Hv u Hu).
Qed.

Theorem hst_large_domain_transfer M (classic : h_classical) (HM : hs_model M)
    (addcert : hfg_add_laws) (subpairs : hst_subpair_laws M)
    (atoms : hst_natural_atomic_agreement M) n phi :
  (exists t, hsn_numeral M (2*n) t) -> pi1_pred_sentenceb phi = true ->
  Provable TH (translate (hsd_interpretation n) (sum_translation phi)) ->
  forall rho, hs_formula_denote M rho (translate (hsd_interpretation 0) phi).
Proof.
  intros [t Ht] Hpi Hproof rho.
  assert (Hsrc : formula_wf TPred phi = true /\ closed phi = true /\ pi1_matrixb phi = true).
  { unfold pi1_pred_sentenceb in Hpi. repeat rewrite andb_true_iff in Hpi. tauto. }
  destruct Hsrc as [Hw [Hclosed Hp]].
  destruct (hsn_empty_exists M classic HM) as [z Hz].
  assert (Hzmargin : hfm_margin M n z).
  { split; [exact (hsn_empty_natural M classic HM z Hz)|].
    exact (hmd_numeral_margin M classic HM n 0 (2*n) z t Hz Ht ltac:(lia)). }
  assert (Hpair : hst_pair_valuation M (hfm_margin M n) (fun _ => z) (fun _ => z)).
  { intro i. split; [exact Hzmargin|]. split; [exact Hzmargin|].
    apply (proj2 (hfg_add_zero M classic addcert HM z z z (proj1 Hzmargin) Hz)).
    apply hs_model_reflexive, HM. }
  assert (Hsum : hfm_denote M (hsd_interpretation 0) (hfm_margin M n)
    (fun _ => z) (sum_translation phi)).
  { apply (proj1 (hfm_translation_denote M classic n h_full_nat_exp_template h_full_nat_add_template
      h_full_nat_mul_template (sum_translation phi) (fun _ => z))).
    exact (hs_provable_sound M HM _ Hproof (fun _ => z)). }
  assert (Hfull : hfm_denote M (hsd_interpretation 0) (hss_nat M) (fun _ => z) phi).
  { apply (hst_pi1_forward M classic HM (hfm_margin M n) (hfm_margin_downward M classic HM n)
      subpairs (hst_atomic_downward M classic HM (hfm_margin M n)
        (hfm_margin_downward M classic HM n) atoms)
      (hmd_natural_pair_decomposition M classic HM addcert n (ex_intro _ t Ht))
      phi Hp Hw (fun _ => z) (fun _ => z) Hpair Hsum). }
  apply (proj2 (hsd_nat_translation_denote M classic HM phi rho)).
  apply (proj1 (hfm_denote_ext_scoped M (hsd_interpretation 0) (hss_nat M) phi 0
    (fun _ => z) rho (hsd_interpretation_scoped 0) Hclosed ltac:(intros i Hi; lia))).
  exact Hfull.
Qed.

Theorem hst_finite_margin_removal (classic : h_classical)
    (addcert : hfg_add_laws) (mulcert : hfg_mul_laws)
    (expcert : hfg_exp_laws)
    (subpairs : forall M, hs_model M -> hst_subpair_laws M)
    (atoms : forall M, hs_model M -> hst_natural_atomic_agreement M) n phi :
  pi1_pred_sentenceb phi = true -> Provable TEA (ea_double_superexp_translation phi) ->
  Provable TH (translate (hsd_interpretation n) (sum_translation phi)) ->
  Provable TH (translate (hsd_interpretation 0) phi).
Proof.
  intros Hpi Hea Hmargin.
  assert (Hsrc : formula_wf TPred phi = true /\ closed phi = true).
  { unfold pi1_pred_sentenceb in Hpi. repeat rewrite andb_true_iff in Hpi. tauto. }
  destruct Hsrc as [Hw Hclosed].
  apply (@h_model_semantic_completeness classic).
  - apply translate_language; [apply hsd_interpretation_language|exact Hw].
  - apply translate_closed; [apply hsd_interpretation_scoped|exact Hclosed].
  - intros M HM rho.
    assert (Hcase : (exists t, hsn_numeral M (2*n) t) \/ ~ exists t, hsn_numeral M (2*n) t).
    { apply classic. tauto. }
    destruct Hcase as [Hexists|Hmissing].
    + exact (hst_large_domain_transfer M classic HM addcert (subpairs M HM) (atoms M HM)
        n phi Hexists Hpi Hmargin rho).
    + exact (hsd_ea_double_superexp_small classic addcert mulcert expcert (2*n) phi
        Hpi Hea M HM Hmissing rho).
Qed.

Print Assumptions hst_bounded_transfer.
Print Assumptions hst_atomic_downward.
Print Assumptions hst_pi1_forward.
Print Assumptions hst_large_domain_transfer.
Print Assumptions hst_finite_margin_removal.
