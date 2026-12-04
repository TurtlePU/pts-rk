(** Compositional language and scope guards for H-specific axiom clauses. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EAProofSyntaxPatterns EAProofSyntaxH EAProofSyntaxHConstructors EAProofSyntaxHGuards
  EAProofSyntaxTransformTermInstances EAProofSyntaxTransformRenaming
  EAProofPredicateHilbertBindings EAProofPredicateContextGuards
  EAProofPredicateNumeral EAProofPredicateNumeralAxiom EAProofPredicateNumeralGuards
  EAProofPredicateBinaryHAxioms EAProofPredicateSeparationAxiom
  EAProofSyntaxTransformScoped.
Unset Implicit Arguments.

Lemma eap_guard_lift_language amount source output : term_wf TEA amount = true ->
  term_wf TEA source = true -> term_wf TEA output = true ->
  formula_wf TEA (eapt_lift_term_formula amount source output) = true.
Proof. intros Ha Hs Ho. exact (proj1 (proj1 (delta0b_correct TEA _)
  (eapt_lift_term_delta0 amount source output Ha Hs Ho))). Qed.
Lemma eap_guard_ren_language cutoff source output : term_wf TEA cutoff = true ->
  term_wf TEA source = true -> term_wf TEA output = true ->
  formula_wf TEA (eapt_ren_formula cutoff source output) = true.
Proof. intros Ha Hs Ho. exact (proj1 (proj1 (delta0b_correct TEA _)
  (eapt_ren_formula_delta0 cutoff source output Ha Hs Ho))). Qed.

Lemma eap_binary_h_matrix_language k tag claim a b ar br :
  term_wf TEA tag = true -> term_wf TEA claim = true ->
  term_wf TEA a = true -> term_wf TEA b = true -> term_wf TEA ar = true -> term_wf TEA br = true ->
  formula_wf TEA (eap_binary_h_matrix k tag claim a b ar br) = true.
Proof.
  intros Htag Hclaim Ha Hb Har Hbr. unfold eap_binary_h_matrix.
  apply eap_guard_and_language; [now apply eap_h_diagram_language|].
  apply eap_guard_and_language; [now apply eap_h_diagram_language|].
  apply eap_guard_and_language; [apply eap_guard_lift_language; assumption || reflexivity|].
  apply eap_guard_and_language.
  - apply eap_guard_lift_language; try assumption. destruct k; reflexivity.
  - apply eap_guard_and_language; apply eap_pattern_language;
      try assumption; try (intros; reflexivity); intros [|[|[|i]]]; assumption.
Qed.

Lemma eap_binary_h_matrix_scoped kind k tag claim a b ar br :
  scoped_term k tag = true -> scoped_term k claim = true ->
  scoped_term k a = true -> scoped_term k b = true -> scoped_term k ar = true -> scoped_term k br = true ->
  scoped k (eap_binary_h_matrix kind tag claim a b ar br) = true.
Proof.
  intros Htag Hclaim Ha Hb Har Hbr. unfold eap_binary_h_matrix.
  apply eap_guard_and_scoped; [now apply eap_h_diagram_scoped|].
  apply eap_guard_and_scoped; [now apply eap_h_diagram_scoped|].
  apply eap_guard_and_scoped; [apply eapt_lift_term_scoped; assumption || reflexivity|].
  apply eap_guard_and_scoped.
  - apply eapt_lift_term_scoped; try assumption. destruct kind; reflexivity.
  - apply eap_guard_and_scoped; apply eap_pattern_scoped;
      try assumption; try (intros; reflexivity); intros [|[|[|i]]]; assumption.
Qed.

Theorem eap_binary_h_axiom_language k tag claim : term_wf TEA tag = true -> term_wf TEA claim = true ->
  formula_wf TEA (eap_binary_h_axiom_formula k tag claim) = true.
Proof.
  intros Htag Hclaim. apply eph_exists_language.
  - cbn [add term_wf fn2_ok]. now rewrite Htag,Hclaim.
  - apply eap_binary_h_matrix_language; try reflexivity; rewrite eph_lift_language; assumption.
Qed.
Theorem eap_binary_h_axiom_scoped kind k tag claim : scoped_term k tag = true -> scoped_term k claim = true ->
  scoped k (eap_binary_h_axiom_formula kind tag claim) = true.
Proof.
  intros Htag Hclaim. apply eph_exists_scoped.
  - cbn [add scoped_term]. now rewrite Htag,Hclaim.
  - apply eap_binary_h_matrix_scoped; try (rewrite eap_axiom_lift_scoped; assumption);
      cbn [scoped_term]; apply Nat.ltb_lt; lia.
Qed.

Lemma eap_sep_matrix_language tag claim a p ar pr :
  term_wf TEA tag = true -> term_wf TEA claim = true ->
  term_wf TEA a = true -> term_wf TEA p = true -> term_wf TEA ar = true -> term_wf TEA pr = true ->
  formula_wf TEA (eap_sep_matrix tag claim a p ar pr) = true.
Proof.
  intros Htag Hclaim Ha Hp Har Hpr. unfold eap_sep_matrix.
  apply eap_guard_and_language; [now apply eap_h_diagram_language|].
  apply eap_guard_and_language; [apply eap_guard_ren_language; assumption || reflexivity|].
  apply eap_guard_and_language; [apply eap_guard_lift_language; assumption || reflexivity|].
  apply eap_guard_and_language; apply eap_pattern_language;
    try assumption; try (intros; reflexivity); intros [|[|[|i]]]; assumption.
Qed.
Lemma eap_sep_matrix_scoped k tag claim a p ar pr :
  scoped_term k tag = true -> scoped_term k claim = true ->
  scoped_term k a = true -> scoped_term k p = true -> scoped_term k ar = true -> scoped_term k pr = true ->
  scoped k (eap_sep_matrix tag claim a p ar pr) = true.
Proof.
  intros Htag Hclaim Ha Hp Har Hpr. unfold eap_sep_matrix.
  apply eap_guard_and_scoped; [now apply eap_h_diagram_scoped|].
  apply eap_guard_and_scoped; [apply eapt_ren_formula_scoped; assumption || reflexivity|].
  apply eap_guard_and_scoped; [apply eapt_lift_term_scoped; assumption || reflexivity|].
  apply eap_guard_and_scoped; apply eap_pattern_scoped;
    try assumption; try (intros; reflexivity); intros [|[|[|i]]]; assumption.
Qed.
Theorem eap_sep_axiom_language tag claim : term_wf TEA tag = true -> term_wf TEA claim = true ->
  formula_wf TEA (eap_sep_axiom_formula tag claim) = true.
Proof.
  intros Htag Hclaim. apply eph_exists_language.
  - cbn [add term_wf fn2_ok]. now rewrite Htag,Hclaim.
  - apply eap_sep_matrix_language; try reflexivity; rewrite eph_lift_language; assumption.
Qed.
Theorem eap_sep_axiom_scoped k tag claim : scoped_term k tag = true -> scoped_term k claim = true ->
  scoped k (eap_sep_axiom_formula tag claim) = true.
Proof.
  intros Htag Hclaim. apply eph_exists_scoped.
  - cbn [add scoped_term]. now rewrite Htag,Hclaim.
  - apply eap_sep_matrix_scoped; try (rewrite eap_axiom_lift_scoped; assumption);
      cbn [scoped_term]; apply Nat.ltb_lt; lia.
Qed.

Lemma eap_hnum_matrix_language a c n d : term_wf TEA a = true -> term_wf TEA c = true ->
  term_wf TEA n = true -> term_wf TEA d = true -> formula_wf TEA (eap_hnum_matrix a c n d) = true.
Proof.
  intros Ha Hc Hn Hd. unfold eap_hnum_matrix. apply eap_guard_and_language.
  - now apply eap_numeral_language.
  - apply eap_guard_and_language.
    + apply eap_pattern_language; try assumption; intros; assumption || apply eap_literal_language.
    + apply eap_pattern_language; intros; assumption || reflexivity.
Qed.
Lemma eap_hnum_matrix_scoped k a c n d : scoped_term k a = true -> scoped_term k c = true ->
  scoped_term k n = true -> scoped_term k d = true -> scoped k (eap_hnum_matrix a c n d) = true.
Proof.
  intros Ha Hc Hn Hd. unfold eap_hnum_matrix. apply eap_guard_and_scoped.
  - now apply eap_numeral_scoped.
  - apply eap_guard_and_scoped.
    + apply eap_pattern_scoped; try assumption; intros; assumption || apply eap_literal_scoped.
    + apply eap_pattern_scoped; intros; assumption || reflexivity.
Qed.
Theorem eap_hnum_axiom_language tag claim : term_wf TEA tag = true -> term_wf TEA claim = true ->
  formula_wf TEA (eap_hnum_axiom_formula tag claim) = true.
Proof.
  intros Htag Hclaim. apply eph_exists_language.
  - cbn [add term_wf fn2_ok]. now rewrite Htag,Hclaim.
  - apply eap_hnum_matrix_language; try reflexivity; rewrite eph_lift_language; assumption.
Qed.
Theorem eap_hnum_axiom_scoped k tag claim : scoped_term k tag = true -> scoped_term k claim = true ->
  scoped k (eap_hnum_axiom_formula tag claim) = true.
Proof.
  intros Htag Hclaim. apply eph_exists_scoped.
  - cbn [add scoped_term]. now rewrite Htag,Hclaim.
  - apply eap_hnum_matrix_scoped; try (rewrite eap_axiom_lift_scoped; assumption);
      cbn [scoped_term]; apply Nat.ltb_lt; lia.
Qed.

Print Assumptions eap_binary_h_axiom_language.
Print Assumptions eap_binary_h_axiom_scoped.
Print Assumptions eap_sep_axiom_language.
Print Assumptions eap_sep_axiom_scoped.
Print Assumptions eap_hnum_axiom_language.
Print Assumptions eap_hnum_axiom_scoped.
