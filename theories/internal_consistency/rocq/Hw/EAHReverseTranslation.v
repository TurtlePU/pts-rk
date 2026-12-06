(** The reverse implication for the exact accepted predicate Pi1 grammar.
    A finite tuple of parameters in the actual S cut is represented in one
    actual bounded H model. Bounded formula agreement then transfers any
    proposed counterexample to the given H theorem. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation
  SuperexponentialCut EAInterpretation HInterpretation HFullNatGraphs FullNATInterpretation
  EARelationalSemantics EARelationalModelLaws EASumSemantics EACutSumSemantics
  EAPredicateCut EAModelCompleteness EAPredicateFinitePrefix HFiniteMarginSemantics
  HRelationalSemantics EAAckermannModelCarrier EAAckermannModel
  EAAckermannCutModels EAAckermannBoundedAgreement CertifiedForwardTranslation.
Unset Implicit Arguments.
Local Opaque h_full_nat_exp_template h_full_nat_add_template h_full_nat_mul_template.

Theorem h_ea_superexp_reverse (classic : forall P : Prop, ~~P -> P) margin phi :
  pi1_pred_sentenceb phi = true ->
  Provable TH (full_nat_translation margin phi) ->
  Provable TEA (ea_superexp_translation phi).
Proof.
  intros Haccepted Hproof.
  pose proof Haccepted as Hguards. unfold pi1_pred_sentenceb in Hguards.
  repeat rewrite andb_true_iff in Hguards. destruct Hguards as [[Hlanguage Hclosed] _].
  apply (@ea_model_semantic_completeness classic (ea_superexp_translation phi)).
  - exact (ea_superexp_translation_language phi Hlanguage).
  - exact (ea_superexp_translation_scoped 0 phi Hclosed).
  - intros M HM rho. pose (A := er_model_algebra M HM).
    apply (proj2 (eas_interpretation_denote M A superexp_cut_template phi
      (superexp_cut_formula_scoped 1 (Var 0) eq_refl) Hlanguage rho)).
    apply classic. intro Hfalse.
    destruct (hfm_accepted_decompose phi Haccepted) as (arity & matrix & Hpositive & Ephi & Hb & Hw & Hs).
    rewrite Ephi in Hfalse.
    destruct (eapf_prefix_counterexample M classic (eas_domain M superexp_cut_template)
      arity matrix rho Hfalse) as [parameters [Hcut Hmatrix]].
    destruct (eacm_parameter_model M classic HM margin arity parameters Hcut)
      as (n & D & c & z & tau & Hz & Hhead & Htrace & Hrelated).
    pose (H := eah_structure M c D n D D z).
    pose (HH := eah_tower_model M classic HM c D n D D z Hz Hhead Htrace).
    assert (Htarget : er_formula_denote H tau (full_nat_translation margin matrix)).
    { apply (eapf_translated_closed_prefix H (hr_algebra H HH)
        (full_nat_interpretation margin) arity matrix tau).
      - exact (h_nat_minus_template_scoped margin).
      - intro sigma. apply (hr_provable_sound H classic HH _); rewrite <- Ephi; exact Hproof.
      - intros i Hi. exact (proj2 (Hrelated i Hi)). }
    apply Hmatrix.
    apply (proj2 (epn_bounded_absolute M (eas_domain M superexp_cut_template) matrix
      ltac:(intros x y Hxy Hy; exact (eas_superexp_downward M classic HM x y Hy Hxy))
      Hb Hw arity parameters Hs Hcut)).
    exact (proj2 (eob_bounded_agreement M classic HM c D n D D z Hz Hhead Htrace
      margin matrix Hb Hw arity parameters tau Hs Hrelated) Htarget).
Qed.

Theorem ea_h_superexp_equivalence (classic : forall P : Prop, ~~P -> P) phi :
  pi1_pred_sentenceb phi = true ->
  (Provable TEA (ea_superexp_translation phi) <->
    exists margin, Provable TH (full_nat_translation margin phi)).
Proof.
  intro Hphi. split.
  - exact (ea_h_superexp_conservation classic phi Hphi).
  - intros [margin Hproof]. exact (h_ea_superexp_reverse classic margin phi Hphi Hproof).
Qed.

Print Assumptions h_ea_superexp_reverse.
Print Assumptions ea_h_superexp_equivalence.
