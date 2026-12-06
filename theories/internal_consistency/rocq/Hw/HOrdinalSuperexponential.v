(** Entry of actual natural ordinals into the exact coded EA S cut.
    The model argument consumes validity of the concrete bounded tower
    formulas in every original EA model. It uses a displayed H formula for
    core-natural induction, rather than induction over an arbitrary predicate. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation
  HInterpretation HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore
  HSetoidFiniteRank HSetoidCoreInduction HSetoidCardinalSets HSetoidCardinalRelations
  HSetoidCardinalOperations HSetoidCardinalBijections HOrdinalCardinalComparison
  HNativeLaws
  SuperexponentialCut EARelationalSemantics EARelationalModelLaws EACodedTraceLaws
  HCardinalTermEvaluation HCardinalBoundedFormulas HCardinalRelationalAlgebra HCardinalEAModel.
Unset Implicit Arguments.

(** Compatibility interface for the retained historical proof suppliers.
    The forward argument below uses [eac_coded_trace_laws] instead. *)
Record hse_tower_certificates : Prop := {
  hse_tower_zero : Provable TEA (bounded_tower_formula zero zero);
  hse_tower_step : Provable TEA
    (Imp (bounded_tower_formula (Var 0) (Var 1))
      (bounded_tower_formula (succ (Var 0)) (exp2 (Var 1))))
}.

Definition hse_tower_body_subst i :=
  match i with 0 => Var 0 | 1 => vh (Var 0) | 2 => Var 1 | _ => Var 2 end.
Definition hse_tower_body :=
  subst hse_tower_body_subst
    (hcf_translate (Var 2) (Var 3) (bounded_tower_formula (Var 0) (Var 1))).

Theorem hse_tower_body_language : formula_wf TH hse_tower_body = true.
Proof.
  unfold hse_tower_body. apply formula_wf_subst.
  - intros [|[|[|i]]]; reflexivity.
  - apply hcf_translate_language; [apply bounded_tower_formula_bounded|reflexivity|reflexivity].
Qed.

Definition hse_tower_valuation M (classic : h_classical) (HM : hs_model M) tag0 tag1 anchor
    (Hanchor : hss_rank_core M anchor) (H0 : hss_rank_core M tag0)
    (H1 : hss_rank_core M tag1) a (Ha : hss_rank_core M a) :
    er_valuation (hce_cardinal_structure M tag0 tag1 anchor Hanchor) :=
  fun i => match i with
    | 0 => exist _ a Ha
    | 1 => exist _ (hs_hierarchy M a)
        (hss_rank_core_vclosed M (hn_rank_core_laws classic) HM a Ha)
    | 2 => exist _ tag0 H0
    | _ => exist _ tag1 H1
    end.

Theorem hse_tower_body_denote M (classic : h_classical) (HM : hs_model M)
    tag0 tag1 anchor (Hanchor : hss_rank_core M anchor)
    (H0 : hss_rank_core M tag0) (H1 : hss_rank_core M tag1)
    (Hneq : ~ hs_equality M tag0 tag1) a (Ha : hss_rank_core M a) :
  hs_formula_denote M (hs_extend M a (hs_extend M tag0 (hs_extend M tag1
    (fun _ => anchor)))) hse_tower_body <->
  er_formula_denote (hce_cardinal_structure M tag0 tag1 anchor Hanchor)
    (hse_tower_valuation M classic HM tag0 tag1 anchor Hanchor H0 H1 a Ha)
    (bounded_tower_formula (Var 0) (Var 1)).
Proof.
  unfold hse_tower_body. rewrite hs_formula_denote_subst.
  transitivity (hs_formula_denote M
    (fun i => proj1_sig (hse_tower_valuation M classic HM tag0 tag1 anchor Hanchor H0 H1 a Ha i))
    (hcf_translate (Var 2) (Var 3) (bounded_tower_formula (Var 0) (Var 1)))).
  - apply hs_formula_denote_ext. intros [|[|[|i]]]; reflexivity.
  - apply (hcf_translate_denote M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic)
      HM tag0 tag1 anchor Hanchor H0 H1
      (hce_cardinal_algebra M classic HM tag0 tag1 anchor Hanchor H0 H1 Hneq)).
    + apply bounded_tower_formula_bounded.
    + apply bounded_tower_formula_language; reflexivity.
    + reflexivity.
    + reflexivity.
Qed.

Definition hse_zero_subst i := match i with 0 | 1 => zero | _ => Var i end.
Definition hse_step_subst i :=
  match i with 0 => succ (Var 0) | 1 => exp2 (Var 1) | _ => Var i end.

Theorem hse_tower_zero_values E (classic : h_classical) (HE : er_model E)
    (laws : eac_coded_trace_laws) rho :
  er_zero E (rho 0) -> er_zero E (rho 1) ->
  er_formula_denote E rho (bounded_tower_formula (Var 0) (Var 1)).
Proof.
  intros H0 H1. pose (A := er_model_algebra E HE).
  assert (Hsigma : forall i, er_term_denote E rho (hse_zero_subst i) (rho i)).
  { intros [|[|i]]; cbn [hse_zero_subst er_term_denote]; auto.
    apply er_eq_refl, A. }
  pose proof (er_formula_denote_subst E A rho rho hse_zero_subst
    (bounded_tower_formula (Var 0) (Var 1)) Hsigma) as Hsubst.
  rewrite bounded_tower_formula_subst in Hsubst.
  apply (proj1 Hsubst).
  exact (eac_zero_valid laws E HE rho).
Qed.

Theorem hse_tower_step_values E (classic : h_classical) (HE : er_model E)
    (laws : eac_coded_trace_laws) rho tau :
  er_successor E (rho 0) (tau 0) -> er_exponent E (rho 1) (tau 1) ->
  (forall i, er_equality E (rho (S (S i))) (tau (S (S i)))) ->
  er_formula_denote E rho (bounded_tower_formula (Var 0) (Var 1)) ->
  er_formula_denote E tau (bounded_tower_formula (Var 0) (Var 1)).
Proof.
  intros Hsucc Hexp Htail Htower. pose (A := er_model_algebra E HE).
  assert (Hsigma : forall i, er_term_denote E rho (hse_step_subst i) (tau i)).
  { intros [|[|i]]; cbn [hse_step_subst er_term_denote succ exp2].
    - exists (rho 0). split; [apply er_eq_refl, A|exact Hsucc].
    - exists (rho 1). split; [apply er_eq_refl, A|exact Hexp].
    - apply Htail. }
  pose proof (er_formula_denote_subst E A rho tau hse_step_subst
    (bounded_tower_formula (Var 0) (Var 1)) Hsigma) as Hsubst.
  rewrite bounded_tower_formula_subst in Hsubst.
  apply (proj1 Hsubst).
  exact (eac_step_valid laws E HE rho Htower).
Qed.

Theorem hse_core_nat_tower M (classic : h_classical) (HM : hs_model M)
    (laws : eac_coded_trace_laws)
    tag0 tag1 anchor (Hanchor : hss_rank_core M anchor)
    (H0 : hss_rank_core M tag0) (H1 : hss_rank_core M tag1)
    (Hneq : ~ hs_equality M tag0 tag1) a (Ha : hss_core_nat M a) :
  er_formula_denote (hce_cardinal_structure M tag0 tag1 anchor Hanchor)
    (hse_tower_valuation M classic HM tag0 tag1 anchor Hanchor H0 H1 a
      (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM a Ha))
    (bounded_tower_formula (Var 0) (Var 1)).
Proof.
  pose (E := hce_cardinal_structure M tag0 tag1 anchor Hanchor).
  pose (HE := hce_cardinal_ea_model M classic HM tag0 tag1 anchor Hanchor H0 H1 Hneq).
  apply (proj1 (hse_tower_body_denote M classic HM tag0 tag1 anchor Hanchor H0 H1 Hneq a _)).
  apply (hss_core_nat_formula_induction M classic (hn_rank_core_laws classic)
    (hn_regularity_laws classic) HM hse_tower_body
    (hs_extend M tag0 (hs_extend M tag1 (fun _ => anchor))) hse_tower_body_language).
  - intros e He He0.
    apply (proj2 (hse_tower_body_denote M classic HM tag0 tag1 anchor Hanchor H0 H1 Hneq e
      (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM e He))).
    apply (hse_tower_zero_values E classic HE laws).
    + exact He0.
    + exact (hss_empty_v M classic HM e He0).
  - intros n s Hn Hs Hns Hpn.
    pose proof (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM n Hn) as Hncore.
    pose proof (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM s Hs) as Hscore.
    apply (proj2 (hse_tower_body_denote M classic HM tag0 tag1 anchor Hanchor H0 H1 Hneq s Hscore)).
    apply (hse_tower_step_values E classic HE laws
      (hse_tower_valuation M classic HM tag0 tag1 anchor Hanchor H0 H1 n Hncore)).
    + exact (hcs_core_nat_successor_cardinal M classic HM n s Hs Hns).
    + exists (hs_hierarchy M s). split.
      * exact (hss_v_successor_pow M classic (hn_rank_core_laws classic) HM n s Hns).
      * apply (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic)
          (hn_ordinal_trichotomy_laws classic) HM (hs_hierarchy M s)).
        exact (hss_rank_core_vclosed M (hn_rank_core_laws classic) HM s Hscore).
    + intros [|i]; apply (er_eq_refl E (er_model_algebra E HE)).
    + exact (proj1 (hse_tower_body_denote M classic HM tag0 tag1 anchor Hanchor H0 H1 Hneq n Hncore) Hpn).
  - exact Ha.
Qed.

Definition hse_keep_two i := match i with 0 => 0 | 1 => 1 | _ => 0 end.
Definition hse_swap_two i := match i with 0 => 1 | 1 => 0 | _ => i end.

Theorem hse_two_slot_valuation E (A : er_algebra E) p rho tau :
  scoped 2 p = true ->
  er_equality E (rho 0) (tau 0) -> er_equality E (rho 1) (tau 1) ->
  (er_formula_denote E rho p <-> er_formula_denote E tau p).
Proof.
  intros Hp H0 H1.
  assert (Hren : ren hse_keep_two p = p).
  { rewrite ren_as_subst. transitivity (subst Var p); [|apply subst_id].
    eapply subst_ext_scoped with (n := 2); [|exact Hp].
    intros [|[|i]] Hi; [reflexivity|reflexivity|lia]. }
  rewrite <- Hren.
  rewrite (er_formula_denote_ren E A rho hse_keep_two p).
  rewrite (er_formula_denote_ren E A tau hse_keep_two p).
  apply er_formula_valuation_proper; [exact A|].
  intros [|[|i]]; cbn [hse_keep_two]; assumption.
Qed.

Theorem hse_core_nat_in_superexp_cut M (classic : h_classical) (HM : hs_model M)
    (laws : eac_coded_trace_laws)
    tag0 tag1 anchor (Hanchor : hss_rank_core M anchor)
    (H0 : hss_rank_core M tag0) (H1 : hss_rank_core M tag1)
    (Hneq : ~ hs_equality M tag0 tag1)
    (rho : er_valuation (hce_cardinal_structure M tag0 tag1 anchor Hanchor)) :
  hss_core_nat M (proj1_sig (rho 0)) ->
  er_formula_denote (hce_cardinal_structure M tag0 tag1 anchor Hanchor) rho
    (superexp_cut_formula (Var 0)).
Proof.
  intro Ha. pose (E := hce_cardinal_structure M tag0 tag1 anchor Hanchor).
  pose (A := hce_cardinal_algebra M classic HM tag0 tag1 anchor Hanchor H0 H1 Hneq).
  pose (a := proj1_sig (rho 0)).
  pose (Hacore := hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM a Ha).
  pose (v := exist (hss_rank_core M) (hs_hierarchy M a)
    (hss_rank_core_vclosed M (hn_rank_core_laws classic) HM a Hacore)).
  pose (tau := hse_tower_valuation M classic HM tag0 tag1 anchor Hanchor H0 H1 a Hacore).
  pose proof (hse_core_nat_tower M classic HM laws tag0 tag1 anchor Hanchor H0 H1 Hneq a Ha) as Htower.
  change (~ forall z, ~ er_formula_denote E (er_extend E z rho)
    (bounded_tower_formula (Var 1) (Var 0))).
  intro Hnone. apply (Hnone v).
  assert (Hren : ren hse_swap_two (bounded_tower_formula (Var 0) (Var 1)) =
    bounded_tower_formula (Var 1) (Var 0)).
  { rewrite bounded_tower_formula_ren. reflexivity. }
  rewrite <- Hren. apply (proj2 (er_formula_denote_ren E A _ hse_swap_two _)).
  assert (Hsc : scoped 2 (bounded_tower_formula (Var 0) (Var 1)) = true).
  { apply bounded_tower_formula_scoped; reflexivity. }
  apply (proj2 (hse_two_slot_valuation E A (bounded_tower_formula (Var 0) (Var 1))
    (fun i => er_extend E v rho (hse_swap_two i)) tau Hsc
    (er_eq_refl E A (rho 0)) (er_eq_refl E A v))).
  exact Htower.
Qed.

Print Assumptions hse_tower_body_language.
Print Assumptions hse_tower_body_denote.
Print Assumptions hse_tower_zero_values.
Print Assumptions hse_tower_step_values.
Print Assumptions hse_core_nat_tower.
Print Assumptions hse_core_nat_in_superexp_cut.
