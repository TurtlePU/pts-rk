(** Public, fixed arithmetic target of the EA-to-H translation.
    All three graph slots contain the exact full-NAT definitions, including
    their finite extension at the top of an H model. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool.
From Hw Require Import Syntax Theories RelationalInterpretation HInterpretation HFullNatGraphs.
Unset Implicit Arguments.

Definition full_nat_interpretation n := h_nat_interpretation n
  h_full_nat_exp_template h_full_nat_add_template h_full_nat_mul_template.
Definition full_nat_translation n p := translate (full_nat_interpretation n) p.
Definition full_nat_target_checked n p :=
  if pi1_pred_sentenceb p then Some (full_nat_translation n p) else None.

Theorem full_nat_interpretation_scoped n :
  interpretation_scopedb (full_nat_interpretation n) = true.
Proof.
  apply h_nat_interpretation_scoped; [apply h_full_nat_exp_template_scoped|
    apply h_full_nat_add_template_scoped|apply h_full_nat_mul_template_scoped].
Qed.
Theorem full_nat_interpretation_language n :
  interpretation_languageb (full_nat_interpretation n) = true.
Proof.
  apply h_nat_interpretation_language; [apply h_full_nat_exp_template_language|
    apply h_full_nat_add_template_language|apply h_full_nat_mul_template_language].
Qed.
Theorem full_nat_translation_language n p : formula_wf TPred p = true ->
  formula_wf TH (full_nat_translation n p) = true.
Proof. apply translate_language, full_nat_interpretation_language. Qed.
Theorem full_nat_translation_scoped n k p : scoped k p = true ->
  scoped k (full_nat_translation n p) = true.
Proof. apply translate_scoped, full_nat_interpretation_scoped. Qed.
Theorem full_nat_translation_subst n sigma p :
  full_nat_translation n (subst sigma p) = subst sigma (full_nat_translation n p).
Proof. apply translate_subst, full_nat_interpretation_scoped. Qed.
Theorem full_nat_target_checked_exact n p q :
  full_nat_target_checked n p = Some q <->
  pi1_pred_sentenceb p = true /\ q = full_nat_translation n p.
Proof.
  unfold full_nat_target_checked. destruct (pi1_pred_sentenceb p).
  - split.
    + intro H. inversion H; subst. auto.
    + intros [_ ->]. reflexivity.
  - split; [discriminate|intros [H _]; discriminate].
Qed.
Theorem full_nat_target_checked_language n p q :
  full_nat_target_checked n p = Some q -> formula_wf TH q = true /\ closed q = true.
Proof.
  rewrite full_nat_target_checked_exact. intros [Hp ->].
  unfold pi1_pred_sentenceb in Hp. repeat rewrite andb_true_iff in Hp.
  split.
  - apply full_nat_translation_language. tauto.
  - apply full_nat_translation_scoped. tauto.
Qed.

Print Assumptions full_nat_interpretation_scoped.
Print Assumptions full_nat_interpretation_language.
Print Assumptions full_nat_translation_language.
Print Assumptions full_nat_translation_scoped.
Print Assumptions full_nat_translation_subst.
Print Assumptions full_nat_target_checked_exact.
Print Assumptions full_nat_target_checked_language.
