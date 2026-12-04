(** Forward EA-to-H conservation for the fixed full-NAT arithmetic graphs.
    All EA proof suppliers and all model constructions are concrete. *)
From Stdlib Require Import Bool.Bool Lia.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation HInterpretation
  EAInterpretation SuperexponentialCut FullNATInterpretation
  HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore HSetoidFiniteRank
  HNativeLaws HFullNatGraphs HFullNatGraphLaws HFullNatGraphAgreement
  HOrdinalSuperexponential HOrdinalCutTransfer EACodedTraceSuppliers
  HFiniteMarginSemantics HFiniteMarginConsequence HFullNatSumAgreement
  EARelationalSemantics EARelationalModelLaws
  HCardinalTermEvaluation HCardinalRelationalAlgebra HCardinalRelationalBase HCardinalEAModel
  SumInterpretation SumRelationalPairs EASumSemantics EASumTransfer.
Unset Implicit Arguments.
Local Opaque h_full_nat_exp_template h_full_nat_add_template h_full_nat_mul_template.

Theorem ea_to_h_uniform_graphs (classic : h_classical)
    (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws)
    (exp_cert : hfg_exp_laws) :
  hct_uniform_graph_agreement h_full_nat_exp_template h_full_nat_add_template h_full_nat_mul_template.
Proof.
  intros M HM tag0 tag1 H0 H1 Hneq.
  exact (hfg_graph_agreement M classic add_cert mul_cert exp_cert HM tag0 tag1 H0 H1 Hneq).
Qed.

Theorem ea_to_h_finite_margin (classic : h_classical)
    (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws)
    (exp_cert : hfg_exp_laws) phi :
  pi1_pred_sentenceb phi = true -> Provable TEA (ea_superexp_translation phi) ->
  exists n, Provable TH (full_nat_translation n phi).
Proof.
  exact (hct_ea_to_h_finite_margin classic (eac_actual_coded_trace_laws classic)
    h_full_nat_exp_template h_full_nat_add_template h_full_nat_mul_template phi
    h_full_nat_exp_template_scoped h_full_nat_add_template_scoped h_full_nat_mul_template_scoped
    h_full_nat_exp_template_language h_full_nat_add_template_language h_full_nat_mul_template_language
    (ea_to_h_uniform_graphs classic add_cert mul_cert exp_cert)).
Qed.

Print Assumptions ea_to_h_uniform_graphs.
Print Assumptions ea_to_h_finite_margin.

Theorem ea_to_h_anchor_pairs M (classic : h_classical) (HM : hs_model M)
    tag0 tag1 anchor (Hacore : hss_rank_core M anchor)
    (H0 : hss_rank_core M tag0) (H1 : hss_rank_core M tag1)
    (Hneq : ~ hs_equality M tag0 tag1) : hss_core_nat M anchor ->
  exists rho,
    sum_rel_pair_valuation (hce_cardinal_structure M tag0 tag1 anchor Hacore)
      (eas_domain (hce_cardinal_structure M tag0 tag1 anchor Hacore) superexp_cut_template)
      rho (fun _ => exist (hss_rank_core M) anchor Hacore).
Proof.
  intro Hanchor.
  pose (E := hce_cardinal_structure M tag0 tag1 anchor Hacore).
  pose (A := hce_cardinal_algebra M classic HM tag0 tag1 anchor Hacore H0 H1 Hneq).
  pose (a := exist (hss_rank_core M) anchor Hacore).
  assert (HaS : eas_domain E superexp_cut_template a).
  { exact (hse_core_nat_in_superexp_cut M classic HM (eac_actual_coded_trace_laws classic)
      tag0 tag1 anchor Hacore H0 H1 Hneq (fun _ => a) Hanchor). }
  destruct (er_binary_total E A 0 a a) as [w Hsum].
  exists (fun _ => w). intro i. split; [exact HaS|]. split; [exact HaS|exact Hsum].
Qed.

Theorem ea_to_h_constant_sum_cut M (classic : h_classical) (HM : hs_model M)
    (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws)
    (exp_cert : hfg_exp_laws)
    tag0 tag1 anchor (Hacore : hss_rank_core M anchor)
    (H0 : hss_rank_core M tag0) (H1 : hss_rank_core M tag1)
    (Hneq : ~ hs_equality M tag0 tag1) phi :
  hss_core_nat M anchor -> pi1_pred_sentenceb phi = true ->
  er_formula_denote (hce_cardinal_structure M tag0 tag1 anchor Hacore)
    (fun _ => exist (hss_rank_core M) anchor Hacore)
    (ea_superexp_translation (sum_translation phi)) ->
  forall rho : hfm_cut_valuation M,
    hfm_cut_denote M (full_nat_interpretation 0) rho (sum_translation phi).
Proof.
  intros Hanchor Hpi Hsource rho.
  pose proof (sum_translation_preserves_pi1 phi Hpi) as Hsumaccepted.
  assert (Hclosed : closed (sum_translation phi) = true).
  { unfold pi1_pred_sentenceb in Hsumaccepted.
    repeat rewrite andb_true_iff in Hsumaccepted. tauto. }
  destruct (hfm_accepted_decompose (sum_translation phi) Hsumaccepted)
    as [k [q [Hk [Heq [Hb [Hqw Hqs]]]]]].
  pose (tau := (fun _ => exist (hss_rank_core M) anchor Hacore) :
    er_valuation (hce_cardinal_structure M tag0 tag1 anchor Hacore)).
  assert (Hconstant : hfm_denote M (full_nat_interpretation 0) (hss_core_nat M)
      (hct_project M tag0 tag1 anchor Hacore tau) (sum_translation phi)).
  { rewrite Heq in Hsource |- *.
    exact (hct_prefix_forward M classic HM (eac_actual_coded_trace_laws classic)
      tag0 tag1 anchor Hacore H0 H1 Hneq
      h_full_nat_exp_template h_full_nat_add_template h_full_nat_mul_template
      (hfg_graph_agreement M classic add_cert mul_cert exp_cert HM tag0 tag1 H0 H1 Hneq)
      k q Hb Hqw tau (fun _ => Hanchor) Hsource). }
  apply (proj2 (hfm_cut_denote_exact M (full_nat_interpretation 0) (sum_translation phi) rho)).
  apply (proj1 (hfm_denote_ext_scoped M (full_nat_interpretation 0) (hss_core_nat M)
    (sum_translation phi) 0 (hct_project M tag0 tag1 anchor Hacore tau) (hfm_cut_project M rho)
    (full_nat_interpretation_scoped 0) Hclosed ltac:(intros i Hi; lia))).
  exact Hconstant.
Qed.

Print Assumptions ea_to_h_anchor_pairs.
Print Assumptions ea_to_h_constant_sum_cut.

Theorem ea_double_superexp_sum_cut_valid (classic : h_classical)
    (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws)
    (exp_cert : hfg_exp_laws) phi :
  pi1_pred_sentenceb phi = true -> Provable TEA (ea_double_superexp_translation phi) ->
  hfm_cut_valid (full_nat_interpretation 0) (sum_translation phi).
Proof.
  intros Hpi Hproof M HM anchor Hanchor rho.
  pose (Hacore := hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM anchor Hanchor).
  destruct (hce_cardinal_tags_exist M classic HM anchor Hacore)
    as [tag0 [tag1 [H0 [H1 Hneq]]]].
  destruct (ea_to_h_anchor_pairs M classic HM tag0 tag1 anchor Hacore H0 H1 Hneq Hanchor)
    as [source_rho Hpairs].
  apply (ea_to_h_constant_sum_cut M classic HM add_cert mul_cert exp_cert
    tag0 tag1 anchor Hacore H0 H1 Hneq phi Hanchor Hpi).
  exact (eas_double_cut_sum_forward (hce_cardinal_structure M tag0 tag1 anchor Hacore)
    classic (hce_cardinal_ea_model M classic HM tag0 tag1 anchor Hacore H0 H1 Hneq)
    (hce_cardinal_base_laws M classic HM tag0 tag1 anchor Hacore H0 H1 Hneq)
    phi Hpi Hproof source_rho (fun _ => exist (hss_rank_core M) anchor Hacore) Hpairs).
Qed.

Theorem ea_to_h_full_nat (classic : h_classical)
    (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws)
    (exp_cert : hfg_exp_laws) phi :
  pi1_pred_sentenceb phi = true -> Provable TEA (ea_double_superexp_translation phi) ->
  Provable TH (full_nat_translation 0 phi).
Proof.
  intros Hpi Hproof.
  destruct (h_finite_margin_consequence classic h_full_nat_exp_template h_full_nat_add_template
    h_full_nat_mul_template (sum_translation phi)
    h_full_nat_exp_template_scoped h_full_nat_add_template_scoped h_full_nat_mul_template_scoped
    h_full_nat_exp_template_language h_full_nat_add_template_language h_full_nat_mul_template_language
    (sum_translation_preserves_pi1 phi Hpi)
    (ea_double_superexp_sum_cut_valid classic add_cert mul_cert exp_cert phi Hpi Hproof))
    as [n Hmargin].
  exact (hfs_finite_margin_removal classic add_cert mul_cert exp_cert n phi Hpi Hproof Hmargin).
Qed.

Print Assumptions ea_double_superexp_sum_cut_valid.
Print Assumptions ea_to_h_full_nat.
