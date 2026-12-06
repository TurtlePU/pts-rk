(** Assembly of a one-parameter Delta0 counterproof predicate.  This file
    discharges normalization, literal-cut semantics and original-checker
    theoremhood once finite-model rejection for codes in 2S is supplied.
    The rejection premise is explicit and is not asserted here. *)
From Stdlib Require Import Bool.Bool Lia.
From Hw Require Import Syntax Hilbert Theories EARelationalSemantics
  SumRelationalSemantics EASumSemantics EAInterpretation EAModelCompleteness
  FullNATInterpretation CertifiedForwardTranslation EAPredicateNormalization
  EAPredicateCut EAPredicateBoundedDeltaSyntax EAPredicateBoundedDeltaSemantics
  EADoubleCutDownward.
Unset Implicit Arguments.

Definition eca_predicate_consistency p := epb_delta_negative 1 p.
Definition eca_source_consistency p := ea_double_superexp_translation (eca_predicate_consistency p).
Definition eca_target_consistency p := full_nat_translation 0 (eca_predicate_consistency p).

Theorem eca_consistency_guard p : delta0b TEA p = true -> scoped 1 p = true ->
  pi1_pred_sentenceb (eca_predicate_consistency p) = true.
Proof.
  intros Hp Hs. apply delta0b_correct in Hp as [_ HB].
  exact (epb_delta_negative_guard 1 p HB Hs).
Qed.

Theorem eca_source_language p : delta0b TEA p = true -> scoped 1 p = true ->
  formula_wf TEA (eca_source_consistency p) = true.
Proof.
  intros Hp Hs. pose proof (eca_consistency_guard p Hp Hs) as H.
  unfold pi1_pred_sentenceb in H. apply andb_true_iff in H as [H _].
  apply andb_true_iff in H as [H _].
  exact (ea_double_superexp_translation_language (eca_predicate_consistency p) H).
Qed.
Theorem eca_source_closed p : delta0b TEA p = true -> scoped 1 p = true ->
  closed (eca_source_consistency p) = true.
Proof.
  intros Hp Hs. pose proof (eca_consistency_guard p Hp Hs) as H.
  unfold pi1_pred_sentenceb in H. apply andb_true_iff in H as [H _].
  apply andb_true_iff in H as [_ H].
  exact (ea_double_superexp_translation_scoped 0 (eca_predicate_consistency p) H).
Qed.

Theorem eca_positive_cut_sound M (classic : sum_classical) (HM : er_model M) p rho x :
  delta0b TEA p = true -> scoped 1 p = true ->
  eas_domain M double_superexp_cut_template x ->
  sum_rel_denote M (eas_domain M double_superexp_cut_template) (er_extend M x rho)
    (epb_delta_existential 1 p) -> er_formula_denote M (er_extend M x rho) p.
Proof.
  intros Hp Hs Hx. apply (epb_delta_existential_cut_sound M classic HM
    (eas_domain M double_superexp_cut_template) 1 p (er_extend M x rho)
    (ecd_initial_segment M classic HM) Hp Hs).
  intros [|i] Hi; [exact Hx|lia].
Qed.

Theorem eca_source_valid M (classic : sum_classical) (HM : er_model M) p :
  delta0b TEA p = true -> scoped 1 p = true ->
  (forall x rho, eas_domain M double_superexp_cut_template x ->
    ~er_formula_denote M (er_extend M x rho) p) ->
  forall rho, er_formula_denote M rho (eca_source_consistency p).
Proof.
  intros Hp Hs Hreject rho.
  pose proof (eca_consistency_guard p Hp Hs) as HG.
  unfold pi1_pred_sentenceb in HG. apply andb_true_iff in HG as [HG _].
  apply andb_true_iff in HG as [HW HC].
  unfold eca_source_consistency, ea_double_superexp_translation.
  apply (proj2 (eas_interpretation_denote M (er_model_algebra M HM)
    double_superexp_cut_template (eca_predicate_consistency p) eq_refl HW rho)).
  change (forall x, eas_domain M double_superexp_cut_template x ->
    forall cap, eas_domain M double_superexp_cut_template cap ->
      ~sum_rel_denote M (eas_domain M double_superexp_cut_template)
        (er_extend M cap (er_extend M x rho)) (epb_delta_matrix 1 p S 0)).
  intros x Hx cap Hcap Hmatrix. apply (Hreject x rho Hx).
  apply (eca_positive_cut_sound M classic HM p rho x Hp Hs Hx).
  unfold epb_delta_existential. apply (proj2 (epn_ex_denote M classic
    (eas_domain M double_superexp_cut_template) (er_extend M x rho) _)).
  exists cap. auto.
Qed.

Theorem eca_source_provable (classic : sum_classical) p :
  delta0b TEA p = true -> scoped 1 p = true ->
  (forall M, er_model M -> forall x rho, eas_domain M double_superexp_cut_template x ->
    ~er_formula_denote M (er_extend M x rho) p) ->
  Provable TEA (eca_source_consistency p).
Proof.
  intros Hp Hs Hreject. pose proof (eca_consistency_guard p Hp Hs) as HG.
  unfold pi1_pred_sentenceb in HG. apply andb_true_iff in HG as [HG _].
  apply andb_true_iff in HG as [HW HC].
  apply (@ea_model_semantic_completeness classic (eca_source_consistency p)).
  - now apply ea_double_superexp_translation_language.
  - exact (ea_double_superexp_translation_scoped 0 _ HC).
  - intros M HM. exact (eca_source_valid M classic HM p Hp Hs (Hreject M HM)).
Qed.

Theorem eca_target_provable (classic : sum_classical) p :
  delta0b TEA p = true -> scoped 1 p = true ->
  (forall M, er_model M -> forall x rho, eas_domain M double_superexp_cut_template x ->
    ~er_formula_denote M (er_extend M x rho) p) ->
  Provable TH (eca_target_consistency p).
Proof.
  intros Hp Hs Hreject. apply (ea_h_double_superexp_conservation classic).
  - exact (eca_consistency_guard p Hp Hs).
  - exact (eca_source_provable classic p Hp Hs Hreject).
Qed.

Print Assumptions eca_consistency_guard.
Print Assumptions eca_positive_cut_sound.
Print Assumptions eca_source_provable.
Print Assumptions eca_target_provable.
