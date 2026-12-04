(** The actual H rank core yields a model of the original EA presentation,
    including every guarded bounded induction instance. All derived H proof
    suppliers and all arithmetic algebra/base-law fields are discharged. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool.
From Hw Require Import Syntax Theories TraceFormulas HSetSemantics HSetoidSemantics
  HSetoidFacts HSetoidRankCore HSetoidCardinalSets HSetoidCardinalOperations
  HSetoidCardinalInduction HNativeLaws
  EARelationalSemantics EARelationalModelLaws HCardinalTermEvaluation
  HCardinalBoundedFormulas HCardinalRelationalAlgebra HCardinalRelationalBase.
Unset Implicit Arguments.

Definition hcm_induction_body p :=
  hcf_translate (Var 1) (Var 2) (ren (up_ren (fun n => S (S n))) p).

Theorem hcm_induction_body_language p : delta0b TEA p = true ->
  formula_wf TH (hcm_induction_body p) = true.
Proof.
  intro H. apply delta0b_correct in H as [_ Hb]. unfold hcm_induction_body.
  apply hcf_translate_language; [now apply bounded_ren|reflexivity|reflexivity].
Qed.

Theorem hcm_induction_body_denote M (classic : h_classical) (HM : hs_model M)
    tag0 tag1 anchor (Hanchor : hss_rank_core M anchor)
    (H0 : hss_rank_core M tag0) (H1 : hss_rank_core M tag1) (Hneq : ~ hs_equality M tag0 tag1)
    p : delta0b TEA p = true -> forall
    (rho : er_valuation (hce_cardinal_structure M tag0 tag1 anchor Hanchor))
    x (Hx : hss_rank_core M x),
  (hs_formula_denote M (hs_extend M x (hs_extend M tag0 (hs_extend M tag1
      (fun n => proj1_sig (rho n))))) (hcm_induction_body p) <->
   er_formula_denote (hce_cardinal_structure M tag0 tag1 anchor Hanchor)
      (er_extend (hce_cardinal_structure M tag0 tag1 anchor Hanchor) (exist _ x Hx) rho) p).
Proof.
  intro Hp. apply delta0b_correct in Hp as [Hw Hb]. intros rho x Hx.
  pose (C := hce_cardinal_structure M tag0 tag1 anchor Hanchor).
  pose (A := hce_cardinal_algebra M classic HM tag0 tag1 anchor Hanchor H0 H1 Hneq).
  pose (tau := er_extend C (exist _ x Hx)
    (er_extend C (exist _ tag0 H0) (er_extend C (exist _ tag1 H1) rho))).
  unfold hcm_induction_body.
  transitivity (hs_formula_denote M (fun n => proj1_sig (tau n))
    (hcf_translate (Var 1) (Var 2) (ren (up_ren (fun n => S (S n))) p))).
  - apply hs_formula_denote_ext. intros [|[|[|n]]]; reflexivity.
  - rewrite (hcf_translate_denote M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic)
      HM tag0 tag1 anchor Hanchor H0 H1 A (ren (up_ren (fun n => S (S n))) p)).
    + rewrite (er_formula_denote_ren (hce_cardinal_structure M tag0 tag1 anchor Hanchor) A tau (up_ren (fun n => S (S n))) p).
      apply er_formula_valuation_proper; [exact A|]. intros [|n]; apply er_eq_refl, A.
    + now apply bounded_ren.
    + now rewrite formula_wf_ren.
    + reflexivity.
    + reflexivity.
Qed.

Theorem hce_cardinal_bounded_induction M (classic : h_classical) (HM : hs_model M)
    tag0 tag1 anchor (Hanchor : hss_rank_core M anchor)
    (H0 : hss_rank_core M tag0) (H1 : hss_rank_core M tag1) (Hneq : ~ hs_equality M tag0 tag1) :
  forall p, delta0b TEA p = true ->
    er_formula_induction (hce_cardinal_structure M tag0 tag1 anchor Hanchor) p.
Proof.
  intros p Hp rho Hbase Hstep [a Ha].
  apply (proj1 (hcm_induction_body_denote M classic HM tag0 tag1 anchor Hanchor H0 H1 Hneq p Hp rho a Ha)).
  apply (hcs_cardinal_formula_induction M classic HM a (hcm_induction_body p)
    (hs_extend M tag0 (hs_extend M tag1 (fun n => proj1_sig (rho n)))) Ha).
  - now apply hcm_induction_body_language.
  - intros e He He0.
    apply (proj2 (hcm_induction_body_denote M classic HM tag0 tag1 anchor Hanchor H0 H1 Hneq p Hp rho e He)).
    exact (Hbase (exist _ e He) He0).
  - intros x y Hx Hy Hxy Hpx.
    apply (proj2 (hcm_induction_body_denote M classic HM tag0 tag1 anchor Hanchor H0 H1 Hneq p Hp rho y Hy)).
    apply (Hstep (exist _ x Hx) (exist _ y Hy) Hxy).
    exact (proj1 (hcm_induction_body_denote M classic HM tag0 tag1 anchor Hanchor H0 H1 Hneq p Hp rho x Hx) Hpx).
Qed.

Theorem hce_cardinal_ea_model M (classic : h_classical) (HM : hs_model M)
    tag0 tag1 anchor (Hanchor : hss_rank_core M anchor)
    (H0 : hss_rank_core M tag0) (H1 : hss_rank_core M tag1) (Hneq : ~ hs_equality M tag0 tag1) :
  er_model (hce_cardinal_structure M tag0 tag1 anchor Hanchor).
Proof.
  apply (er_model_from_value_laws _ classic).
  - exact (hce_cardinal_algebra M classic HM tag0 tag1 anchor Hanchor H0 H1 Hneq).
  - exact (hce_cardinal_base_laws M classic HM tag0 tag1 anchor Hanchor H0 H1 Hneq).
  - exact (hce_cardinal_bounded_induction M classic HM tag0 tag1 anchor Hanchor H0 H1 Hneq).
Qed.

Theorem hce_cardinal_ea_sound M (classic : h_classical) (HM : hs_model M)
    tag0 tag1 anchor (Hanchor : hss_rank_core M anchor)
    (H0 : hss_rank_core M tag0) (H1 : hss_rank_core M tag1) (Hneq : ~ hs_equality M tag0 tag1) p :
  Provable TEA p -> forall rho,
    er_formula_denote (hce_cardinal_structure M tag0 tag1 anchor Hanchor) rho p.
Proof.
  apply er_provable_sound; [exact classic|].
  exact (hce_cardinal_ea_model M classic HM tag0 tag1 anchor Hanchor H0 H1 Hneq).
Qed.

Theorem hce_cardinal_ea_model_exists M (classic : h_classical) (HM : hs_model M)
    anchor (Hanchor : hss_rank_core M anchor) :
  exists tag0 tag1, er_model (hce_cardinal_structure M tag0 tag1 anchor Hanchor).
Proof.
  destruct (hce_cardinal_tags_exist M classic HM anchor Hanchor) as [tag0 [tag1 [H0 [H1 Hneq]]]].
  exists tag0, tag1. exact (hce_cardinal_ea_model M classic HM tag0 tag1 anchor Hanchor H0 H1 Hneq).
Qed.

Print Assumptions hcm_induction_body_language.
Print Assumptions hcm_induction_body_denote.
Print Assumptions hce_cardinal_bounded_induction.
Print Assumptions hce_cardinal_ea_model.
Print Assumptions hce_cardinal_ea_sound.
Print Assumptions hce_cardinal_ea_model_exists.
