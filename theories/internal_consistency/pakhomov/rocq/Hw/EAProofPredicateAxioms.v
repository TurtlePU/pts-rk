(** The complete original-EA graph of the frozen THFinite axiom function.
    It represents accepted axiom tags and their exact claims, including open
    formulas and discarded foreign-language instantiation terms. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat NArith.NArith.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess
  ArithmeticGraphs ArithmeticSemantics TraceFormulas EAProofSyntaxAtoms
  EAProofPredicateHilbertSyntax EAProofPredicateHilbertCorrect
  EAProofPredicateDirectAxioms EAProofPredicateNumeralAxiom
  EAProofPredicateBinaryHAxioms EAProofPredicateSeparationAxiom
  EAProofPredicateAxiomFamilies EAProofPredicateQuantifierAxioms.
Set Implicit Arguments.

Definition eap_axiom_formula tag claim :=
  Or (eap_direct_axiom_formula tag claim)
    (Or (eap_vacuous_axiom_formula tag claim)
      (Or (eap_instantiate_axiom_formula tag claim)
        (Or (eap_binary_h_axiom_formula EAP_Ext tag claim)
          (Or (eap_sep_axiom_formula tag claim)
            (Or (eap_binary_h_axiom_formula EAP_Hierarchy tag claim)
              (eap_hnum_axiom_formula tag claim)))))).

Lemma eap_axiom_bounded tag claim : bounded (eap_axiom_formula tag claim).
Proof.
  unfold eap_axiom_formula, Or. repeat first
    [apply eap_direct_axiom_bounded | apply eap_vacuous_axiom_bounded
      | apply eap_instantiate_axiom_bounded | apply eap_binary_h_axiom_bounded
      | apply eap_sep_axiom_bounded | apply eap_hnum_axiom_bounded
      | apply B_Imp | apply B_Not].
Qed.

Theorem eap_axiom_correct rho tag claim :
  formula_denote rho (eap_axiom_formula tag claim) <->
  eph_axiom_relation (term_denote rho tag) (term_denote rho claim).
Proof.
  unfold eap_axiom_formula, eph_axiom_relation.
  rewrite eap_disjunction_denote by (apply bounded_formula_denote_dec, eap_direct_axiom_bounded).
  rewrite eap_direct_axiom_correct.
  rewrite eap_disjunction_denote by (apply bounded_formula_denote_dec, eap_vacuous_axiom_bounded).
  rewrite eap_vacuous_axiom_correct.
  rewrite eap_disjunction_denote by (apply bounded_formula_denote_dec, eap_instantiate_axiom_bounded).
  rewrite eap_instantiate_axiom_correct.
  rewrite eap_disjunction_denote by (apply bounded_formula_denote_dec, eap_binary_h_axiom_bounded).
  rewrite eap_binary_h_axiom_correct.
  rewrite eap_disjunction_denote by (apply bounded_formula_denote_dec, eap_sep_axiom_bounded).
  rewrite eap_sep_axiom_correct.
  rewrite eap_disjunction_denote by (apply bounded_formula_denote_dec, eap_binary_h_axiom_bounded).
  rewrite eap_binary_h_axiom_correct, eap_hnum_axiom_correct.
  split.
  - intros [H|[H|[H|[H|[H|[H|H]]]]]].
    + destruct H as (a & p & _ & Ha & Hp & Hax). exists a,p. auto.
    + destruct H as (p & Wp & Ha & Hp). exists (LVacuous p),(Imp p (All (ren S p))).
      split; [exact Ha|]. split; [exact Hp|]. now apply eap_vacuous_accepted.
    + destruct H as (p & t & Wp & Wq & Ha & Hp). exists (LInstantiate p t),(Imp (All p) (subst0 t p)).
      split; [exact Ha|]. split; [exact Hp|]. now apply eap_instantiate_accepted.
    + destruct H as (a & b & Wa & Wb & Ha & Hp).
      exists (eap_binary_h_tag EAP_Ext a b),(eap_binary_h_claim EAP_Ext a b).
      split; [exact Ha|]. split; [exact Hp|]. now apply eap_binary_h_accepted.
    + destruct H as (a & p & Wa & Wp & Ha & Hp).
      exists (HSep a p),(separation_formula a p).
      split; [exact Ha|]. split; [exact Hp|]. now apply eap_sep_accepted.
    + destruct H as (a & b & Wa & Wb & Ha & Hp).
      exists (eap_binary_h_tag EAP_Hierarchy a b),(eap_binary_h_claim EAP_Hierarchy a b).
      split; [exact Ha|]. split; [exact Hp|]. now apply eap_binary_h_accepted.
    + destruct H as (n & Ha & Hp). exists (HNumeral n),(Ex (numeral n)).
      split; [exact Ha|]. split; [exact Hp|]. apply numeral_axiom_accepted.
  - intros (a & p & Ha & Hp & Hax).
    destruct (eap_direct_tag a) eqn:D.
    + left. exists a,p. auto.
    + pose proof (eap_axiom_supported_accepted a Hax) as Hsupported.
      destruct a as [q r|q r s|q r|q r|q|q t|t|a b c|f a b|f a b c d|
        r a b|r a b c d|r a b c d e f|i a b|q|a b|a q|a b|n];
        try discriminate D.
      * right; left. apply eap_vacuous_axiom_correct.
        eapply eap_vacuous_from_accepted; eassumption.
      * right; right; left. apply eap_instantiate_axiom_correct.
        eapply eap_instantiate_from_accepted; eassumption.
      * change (eap_direct_tag (LFn1 f a b) = true) in Hsupported. congruence.
      * discriminate Hsupported.
      * discriminate Hsupported.
      * change (eap_direct_tag (LRel2 r a b c d) = true) in Hsupported. congruence.
      * discriminate Hsupported.
      * discriminate Hsupported.
      * discriminate Hsupported.
      * right; right; right; left. apply eap_binary_h_axiom_correct.
        eapply (@eap_binary_h_from_accepted rho EAP_Ext a b p tag claim); eassumption.
      * right; right; right; right; left. apply eap_sep_axiom_correct.
        eapply eap_sep_from_accepted; eassumption.
      * right; right; right; right; right; left. apply eap_binary_h_axiom_correct.
        eapply (@eap_binary_h_from_accepted rho EAP_Hierarchy a b p tag claim); eassumption.
      * right; right; right; right; right; right. apply eap_hnum_axiom_correct.
        eapply eap_hnum_from_accepted; eassumption.
Qed.

Example eap_axiom_template_delta0 : delta0b TEA (eap_axiom_formula (Var 0) (Var 1)) = true.
Proof. reflexivity. Qed.
Example eap_axiom_template_scoped : scoped 2 (eap_axiom_formula (Var 0) (Var 1)) = true.
Proof. reflexivity. Qed.

Print Assumptions eap_axiom_correct.
Print Assumptions eap_axiom_template_delta0.
Print Assumptions eap_axiom_template_scoped.
