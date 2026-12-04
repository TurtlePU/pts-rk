(** Composition point for the actual axiom predicate and the bounded local
    proof rules.  The axiom interface includes the frozen generated-claim
    language guard, without restricting unused raw tag fields. *)
From Hw Require Import Syntax Theories ArithmeticGraphs ArithmeticSemantics
  TraceFormulas EAProofSyntaxAtoms EAProofPredicateHilbertSyntax
  EAProofPredicateHilbertPatterns EAProofPredicateHilbertRules
  EAProofPredicateHilbertCorrect.
Unset Implicit Arguments.

Section AxiomInterface.
Variable ax : term -> term -> formula.
Hypothesis ax_bounded : forall a c, bounded (ax a c).
Hypothesis ax_correct : forall rho a c, formula_denote rho (ax a c) <->
  eph_axiom_relation (term_denote rho a) (term_denote rho c).

Theorem eph_ax_clause_denote rho cap c r :
  formula_denote rho (eph_ax_clause ax cap c r) <->
  eph_ax_values (term_denote rho cap) (term_denote rho c) (term_denote rho r).
Proof.
  unfold eph_ax_clause. rewrite bounded_exists_denote by
    (intro x; apply bounded_formula_denote_dec, arithmetic_bounded_and;
      [apply ax_bounded|apply eph_ax_bounded]).
  setoid_rewrite conjunction_denote at 1; [|apply bounded_formula_denote_dec, ax_bounded|
    apply bounded_formula_denote_dec, eph_ax_bounded].
  setoid_rewrite ax_correct. setoid_rewrite eph_ax_numeric.
  cbn [term_denote extend_valuation]. repeat setoid_rewrite term_denote_lift. reflexivity.
Qed.

Theorem eph_rule_denote rho cap A w n c r :
  formula_denote rho (eph_rule_formula ax cap A w n c r) <->
  eph_rule_values (term_denote rho cap) (term_denote rho A) (BinNat.N.to_nat (term_denote rho w))
    (term_denote rho n) (term_denote rho c) (term_denote rho r).
Proof.
  unfold eph_rule_formula. rewrite eap_disjunction_denote by
    (apply bounded_formula_denote_dec, eph_ax_clause_bounded, ax_bounded).
  rewrite eap_disjunction_denote by (apply bounded_formula_denote_dec, eph_mp_clause_bounded).
  rewrite eph_ax_clause_denote, eph_mp_clause_denote, eph_gen_clause_denote. reflexivity.
Qed.

End AxiomInterface.

Print Assumptions eph_ax_clause_denote.
Print Assumptions eph_rule_denote.
