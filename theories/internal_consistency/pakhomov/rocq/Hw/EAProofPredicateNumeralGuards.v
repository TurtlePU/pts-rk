(** Compositional guards for the literal numeral-code trace. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofPredicateNumeral.
Unset Implicit Arguments.

Lemma eap_numeral_step_language : formula_wf TEA eap_numeral_step_formula = true.
Proof. apply eap_pattern_language; reflexivity. Qed.
Lemma eap_numeral_step_scoped k : scoped (S (S k)) eap_numeral_step_formula = true.
Proof. eapply scoped_mono with (n := 2); [lia|reflexivity]. Qed.

Theorem eap_numeral_language n c : term_wf TEA n = true -> term_wf TEA c = true ->
  formula_wf TEA (eap_numeral_formula n c) = true.
Proof.
  intros Hn Hc. unfold eap_numeral_formula. apply bounded_exists_language.
  - cbn [eap_numeral_capacity exp2 mul succ term_wf fn1_ok fn2_ok]. now rewrite Hn, Hc.
  - unfold And; cbn [formula_wf].
    rewrite trace_formula_language, field_formula_language; try reflexivity;
      try apply eap_numeral_step_language; try apply eap_literal_language;
      cbn [succ term_wf fn1_ok]; rewrite ?term_wf_ren; assumption.
Qed.

Theorem eap_numeral_scoped k n c : scoped_term k n = true -> scoped_term k c = true ->
  scoped k (eap_numeral_formula n c) = true.
Proof.
  intros Hn Hc. unfold eap_numeral_formula. apply bounded_exists_scoped.
  - cbn [eap_numeral_capacity exp2 mul succ scoped_term]. now rewrite Hn, Hc.
  - unfold And; cbn [scoped].
    rewrite trace_formula_scoped, field_formula_scoped; try reflexivity;
      try apply eap_numeral_step_scoped; try apply eap_literal_scoped;
      cbn [succ scoped_term]; rewrite ?arithmetic_scoped_lift; assumption.
Qed.

Print Assumptions eap_numeral_language.
Print Assumptions eap_numeral_scoped.
