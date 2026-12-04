(** Inversion of the frozen final-language guard for the H-specific clauses.
    These lemmas do not add a closedness restriction on schema instances. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec SyntaxCodec BitAccess ArithmeticSemantics
  EAProofPredicateDirectAxioms EAProofPredicateNumeralAxiom
  EAProofPredicateBinaryHAxioms EAProofPredicateSeparationAxiom.
Set Implicit Arguments.

Lemma eap_binary_h_fields_wf k a b :
  formula_wf TH (eap_binary_h_claim k a b) = true ->
  term_wf TH a = true /\ term_wf TH b = true.
Proof.
  destruct k; unfold eap_binary_h_claim, extensionality_formula, hierarchy_formula,
    subset, Iff, And, Or, Ex, mem, vh;
    cbn [formula_wf term_wf fn1_ok rel2_ok Nat.eqb]; rewrite !term_wf_ren;
    repeat rewrite andb_true_iff; tauto.
Qed.

Lemma eap_binary_h_from_accepted rho k a b p tc cc :
  term_denote rho tc = word_code (tree_bits (enc_axiom (eap_binary_h_tag k a b))) ->
  term_denote rho cc = word_code (tree_bits (enc_formula p)) ->
  axiom_formula THFinite (eap_binary_h_tag k a b) = Some p ->
  formula_denote rho (eap_binary_h_axiom_formula k tc cc).
Proof.
  intros Htc Hcc Hax. unfold axiom_formula in Hax.
  assert (Hr : raw_axiom THFinite (eap_binary_h_tag k a b) = Some (eap_binary_h_claim k a b))
    by (destruct k; reflexivity).
  rewrite Hr in Hax. apply guard_some in Hax as [Hwf Hp]. subst p.
  rewrite eap_hfinite_formula_language in Hwf.
  destruct (eap_binary_h_fields_wf k a b Hwf) as [Ha Hb].
  apply eap_binary_h_axiom_correct. exists a, b. auto.
Qed.

Lemma eap_sep_fields_wf a p : formula_wf TH (separation_formula a p) = true ->
  term_wf TH a = true /\ formula_wf TH p = true.
Proof.
  unfold separation_formula, Iff, And, Or, Ex, mem.
  cbn [formula_wf term_wf rel2_ok Nat.eqb]. rewrite !term_wf_ren, !formula_wf_ren.
  repeat rewrite andb_true_iff. tauto.
Qed.

Lemma eap_sep_from_accepted rho a p q tc cc :
  term_denote rho tc = word_code (tree_bits (enc_axiom (HSep a p))) ->
  term_denote rho cc = word_code (tree_bits (enc_formula q)) ->
  axiom_formula THFinite (HSep a p) = Some q ->
  formula_denote rho (eap_sep_axiom_formula tc cc).
Proof.
  intros Htc Hcc Hax. unfold axiom_formula in Hax.
  change (guard (formula_wf THFinite (separation_formula a p)) (separation_formula a p) = Some q) in Hax.
  apply guard_some in Hax as [Hwf Hp]. subst q.
  rewrite eap_hfinite_formula_language in Hwf.
  destruct (eap_sep_fields_wf a p Hwf) as [Ha Hp].
  apply eap_sep_axiom_correct. exists a, p. auto.
Qed.

Lemma eap_hnum_from_accepted rho n p tc cc :
  term_denote rho tc = word_code (tree_bits (enc_axiom (HNumeral n))) ->
  term_denote rho cc = word_code (tree_bits (enc_formula p)) ->
  axiom_formula THFinite (HNumeral n) = Some p ->
  formula_denote rho (eap_hnum_axiom_formula tc cc).
Proof.
  intros Htc Hcc Hax. rewrite numeral_axiom_accepted in Hax. injection Hax as <-.
  apply eap_hnum_axiom_correct. exists n. auto.
Qed.

Definition eap_axiom_supported tag := match tag with
  | LVacuous _ | LInstantiate _ _ | HExt _ _ | HSep _ _ | HV _ _ | HNumeral _ => true
  | _ => eap_direct_tag tag end.

Lemma eap_axiom_supported_accepted tag p :
  axiom_formula THFinite tag = Some p -> eap_axiom_supported tag = true.
Proof.
  destruct tag as [q r|q r s|q r|q r|q|q t|a|a b c|f a b|f a b c d|
    r a b|r a b c d|r a b c d e f|i a b|q|a b|a q|a b|n];
    try (intros; reflexivity).
  - destruct f; [intros; reflexivity|]. unfold axiom_formula.
    cbn [raw_axiom formula_wf term_wf fn1_ok Nat.eqb]. rewrite !andb_false_r. discriminate.
  - unfold axiom_formula. cbn [raw_axiom formula_wf term_wf fn2_ok].
    rewrite !andb_false_r. discriminate.
  - unfold axiom_formula. cbn [raw_axiom formula_wf term_wf rel1_ok Iff And].
    rewrite !andb_false_r. discriminate.
  - destruct r; [intros; reflexivity|]. unfold axiom_formula.
    cbn [raw_axiom formula_wf term_wf rel2_ok Nat.eqb Iff And].
    rewrite !andb_false_r. discriminate.
  - unfold axiom_formula. cbn [raw_axiom formula_wf term_wf rel3_ok Iff And].
    rewrite !andb_false_r. discriminate.
  - discriminate.
  - discriminate.
Qed.

Print Assumptions eap_binary_h_from_accepted.
Print Assumptions eap_sep_from_accepted.
Print Assumptions eap_hnum_from_accepted.
Print Assumptions eap_axiom_supported_accepted.
