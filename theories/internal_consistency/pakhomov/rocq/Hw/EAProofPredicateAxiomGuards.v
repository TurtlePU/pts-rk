(** Final compositional guards for the complete frozen axiom graph. *)
From Hw Require Import Syntax Theories EAProofPredicateAxioms
  EAProofPredicateDirectAxioms EAProofPredicateQuantifierAxioms
  EAProofPredicateBinaryHAxioms EAProofPredicateSeparationAxiom EAProofPredicateNumeralAxiom
  EAProofPredicateContextGuards EAProofPredicateHGuards EAProofPredicateQuantifierGuards.
Unset Implicit Arguments.

Theorem eap_axiom_language tag claim : term_wf TEA tag = true -> term_wf TEA claim = true ->
  formula_wf TEA (eap_axiom_formula tag claim) = true.
Proof.
  intros Htag Hclaim. unfold eap_axiom_formula. repeat first [assumption |
    match goal with
    | |- formula_wf TEA (eap_direct_axiom_formula _ _) = true => apply eap_direct_axiom_language
    | |- formula_wf TEA (eap_vacuous_axiom_formula _ _) = true => apply eap_vacuous_axiom_language
    | |- formula_wf TEA (eap_instantiate_axiom_formula _ _) = true => apply eap_instantiate_axiom_language
    | |- formula_wf TEA (eap_binary_h_axiom_formula _ _ _) = true => apply eap_binary_h_axiom_language
    | |- formula_wf TEA (eap_sep_axiom_formula _ _) = true => apply eap_sep_axiom_language
    | |- formula_wf TEA (eap_hnum_axiom_formula _ _) = true => apply eap_hnum_axiom_language
    | |- formula_wf TEA (Or _ _) = true => apply eap_guard_or_language
    end].
Qed.

Theorem eap_axiom_scoped k tag claim : scoped_term k tag = true -> scoped_term k claim = true ->
  scoped k (eap_axiom_formula tag claim) = true.
Proof.
  intros Htag Hclaim. unfold eap_axiom_formula. repeat first [assumption |
    match goal with
    | |- scoped _ (eap_direct_axiom_formula _ _) = true => apply eap_direct_axiom_scoped
    | |- scoped _ (eap_vacuous_axiom_formula _ _) = true => apply eap_vacuous_axiom_scoped
    | |- scoped _ (eap_instantiate_axiom_formula _ _) = true => apply eap_instantiate_axiom_scoped
    | |- scoped _ (eap_binary_h_axiom_formula _ _ _) = true => apply eap_binary_h_axiom_scoped
    | |- scoped _ (eap_sep_axiom_formula _ _) = true => apply eap_sep_axiom_scoped
    | |- scoped _ (eap_hnum_axiom_formula _ _) = true => apply eap_hnum_axiom_scoped
    | |- scoped _ (Or _ _) = true => apply eap_guard_or_scoped
    end].
Qed.

Theorem eap_axiom_delta0 tag claim : term_wf TEA tag = true -> term_wf TEA claim = true ->
  delta0b TEA (eap_axiom_formula tag claim) = true.
Proof. intros. apply delta0b_correct. split; [now apply eap_axiom_language|apply eap_axiom_bounded]. Qed.

Print Assumptions eap_axiom_language.
Print Assumptions eap_axiom_scoped.
Print Assumptions eap_axiom_delta0.
