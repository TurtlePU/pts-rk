(** Complete semantic forward SUM translation inside any original-EA
    relational model. Every arithmetic and cut certificate is concrete. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation SuperexponentialCut EAInterpretation
  EARelationalSemantics EARelationalModelLaws SumArithmeticLaws SumAtomicArithmetic
  SumRelationalSemantics SumRelationalPairs SumRelationalTransfer SumAtomicAgreement SumInterpretation
  EASumBasicLaws EASumAdditionLaws EASumMultiplicationLaws EASumExponentLaws
  EASumDivisionLaws EASumSemantics EACutSumSemantics.
Unset Implicit Arguments.

Theorem eas_actual_atomic_agreement M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) (B : er_base_laws M) DS D : sum_downward M D ->
  sum_rel_atomic_contract M DS D.
Proof.
  intro HD. exact (sum_rel_atomic_agreement M (ea_sum_basic_laws M classic HM B)
    (ea_sum_add_laws M classic HM B)
    (ea_sum_mul_laws M classic HM B) (ea_sum_exp_laws M classic HM B)
    (ea_sum_halving_law M classic HM B)
    classic DS D HD).
Qed.

Theorem eas_double_cut_sum_forward M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) (B : er_base_laws M) phi :
  pi1_pred_sentenceb phi = true -> Provable TEA (ea_double_superexp_translation phi) ->
  forall rho tau, sum_rel_pair_valuation M (eas_domain M superexp_cut_template) rho tau ->
  er_formula_denote M tau (ea_superexp_translation (sum_translation phi)).
Proof.
  intros Hpi Hproof rho tau Hpair.
  assert (Hw : formula_wf TPred phi = true) by
    (unfold pi1_pred_sentenceb in Hpi; repeat rewrite andb_true_iff in Hpi; tauto).
  assert (Hp : pi1_matrixb phi = true) by
    (unfold pi1_pred_sentenceb in Hpi; repeat rewrite andb_true_iff in Hpi; tauto).
  pose (A := er_model_algebra M HM).
  pose (basic := ea_sum_basic_laws M classic HM B).
  pose (addition := ea_sum_add_laws M classic HM B).
  pose (D := eas_domain M superexp_cut_template).
  pose (DS := eas_domain M double_superexp_cut_template).
  pose (HD := eas_superexp_downward M classic HM).
  apply (proj2 (eas_interpretation_denote M A superexp_cut_template (sum_translation phi)
    (superexp_cut_formula_scoped 1 (Var 0) eq_refl) (sum_translation_language phi) tau)).
  apply (sum_rel_pi1_forward M basic addition DS D HD
    (eas_double_superexp_contains_pairs M classic HM)
    (eas_actual_atomic_agreement M classic HM B DS D HD)
    (fun u v _ _ => er_binary_total M A 0 u v) phi Hp Hw rho tau Hpair).
  apply (proj1 (eas_interpretation_denote M A double_superexp_cut_template phi
    (double_superexp_cut_scoped 1 (Var 0) eq_refl) Hw rho)).
  exact (er_provable_sound M classic HM _ Hproof rho).
Qed.

Print Assumptions eas_actual_atomic_agreement.
Print Assumptions eas_double_cut_sum_forward.
