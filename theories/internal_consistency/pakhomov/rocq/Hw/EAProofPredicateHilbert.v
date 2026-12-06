(** Full exact standard-N proof-list correspondence.  The calculus, frozen
    syntax encoding, and chronological checks are the original definitions. *)
From Stdlib Require Import NArith.NArith.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess
  ArithmeticSemantics EAProofPredicateHilbertSyntax EAProofPredicateHilbertCorrect
  EAProofPredicateHilbertArrays EAProofPredicateHilbertArrayCorrect
  EAProofPredicateHilbertPacking EAProofPredicateHilbertArraySyntax
  EAProofPredicateHilbertArraySemantics.
Unset Implicit Arguments.
Open Scope N_scope.

Section AxiomInterface.
Variable ax : term -> term -> formula.
Hypothesis ax_bounded : forall a c, bounded (ax a c).
Hypothesis ax_correct : forall rho a c, formula_denote rho (ax a c) <->
  eph_axiom_relation (term_denote rho a) (term_denote rho c).

Theorem eph_proof_formula_correct rho cap root target p :
  term_denote rho target = eph_code (enc_formula p) ->
  (formula_denote rho (eph_proof_formula ax cap root target) <->
    exists d, term_denote rho root = eph_code (enc_proof d) /\
      term_denote rho root <= term_denote rho cap /\ check_proof THFinite d p = true).
Proof.
  intro Htarget. rewrite (eph_proof_formula_denote ax ax_bounded ax_correct), Htarget. split.
  - intro H. destruct (eph_proof_values_sound _ _ p H) as [d [Hroot Hcheck]].
    destruct H as [count [L [A [R H]]]]. exists d. repeat split; try assumption.
    exact (eph_root_bound _ _ _ _ _ _ _ H).
  - intros [d [Hroot [Hbound Hcheck]]]. rewrite Hroot in *.
    apply eph_proof_values_complete; assumption.
Qed.

End AxiomInterface.
Print Assumptions eph_proof_formula_correct.
