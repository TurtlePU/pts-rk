(** Literal bounded syntax for the chronological proof arrays.  Every helper
    array has the explicit elementary bound 2^((cap+1)*(cap+1)). *)
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess
  ArithmeticGraphs ArithmeticSemantics TraceFormulas EAProofSyntaxPatterns
  EAProofSyntaxH EAProofPredicateHilbertSyntax EAProofPredicateHilbertBindings
  EAProofPredicateHilbertRules.
Unset Implicit Arguments.

Definition eph_array_capacity_term cap := exp2 (mul (succ cap) (succ cap)).
Definition eph_row_matrix ax cap L A R w i s t c r :=
  And (field_formula L w i s) (And (field_formula L w (succ i) t)
    (And (field_formula A w i c) (And (field_formula R w i r)
      (And (eap_h_formula_graph c)
        (And (eph_cons_formula c r t s) (eph_rule_formula ax cap A w i c r)))))).
Definition eph_row_formula ax cap L A R w i := eph_exists 4 cap
  (eph_row_matrix ax (eph_lift 4 cap) (eph_lift 4 L) (eph_lift 4 A)
    (eph_lift 4 R) (eph_lift 4 w) (eph_lift 4 i) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition eph_rows_formula ax cap L A R w n := bounded_forall n
  (Imp (le (succ (Var 0)) (ren_term S n))
    (eph_row_formula ax (ren_term S cap) (ren_term S L) (ren_term S A)
      (ren_term S R) (ren_term S w) (Var 0))).
Definition eph_last_formula A w n target := bounded_exists n
  (And (Eq (succ (Var 0)) (ren_term S n))
    (field_formula (ren_term S A) (ren_term S w) (Var 0) (ren_term S target))).
Definition eph_array_matrix ax cap root target n L A R :=
  And (le one n)
    (And (field_formula L (succ cap) zero root)
      (And (field_formula L (succ cap) n (eap_literal (eph_code (Atom 0))))
        (And (eph_rows_formula ax cap L A R (succ cap) n)
          (eph_last_formula A (succ cap) n target)))).
Definition eph_proof_formula ax cap root target :=
  And (le root cap) (bounded_exists cap
    (eph_exists 3 (eph_array_capacity_term (ren_term S cap))
      (eph_array_matrix ax (eph_lift 4 cap) (eph_lift 4 root) (eph_lift 4 target)
        (Var 3) (Var 2) (Var 1) (Var 0)))).

Lemma eph_row_matrix_bounded ax cap L A R w i s t c r :
  (forall a b, bounded (ax a b)) -> bounded (eph_row_matrix ax cap L A R w i s t c r).
Proof.
  intro Hax. unfold eph_row_matrix. repeat first [apply arithmetic_bounded_and |
    apply field_formula_bounded | apply eap_h_diagram_bounded |
    apply eph_cons_bounded | apply eph_rule_bounded, Hax].
Qed.
Lemma eph_row_formula_bounded ax cap L A R w i :
  (forall a b, bounded (ax a b)) -> bounded (eph_row_formula ax cap L A R w i).
Proof. intro Hax. apply eph_exists_bounded, eph_row_matrix_bounded, Hax. Qed.
Lemma eph_rows_formula_bounded ax cap L A R w n :
  (forall a b, bounded (ax a b)) -> bounded (eph_rows_formula ax cap L A R w n).
Proof. intro Hax. apply bounded_forall_bounded, B_Imp;
  [apply B_Rel2|apply eph_row_formula_bounded, Hax]. Qed.
Lemma eph_last_formula_bounded A w n target : bounded (eph_last_formula A w n target).
Proof. apply bounded_exists_bounded, arithmetic_bounded_and; [apply B_Eq|apply field_formula_bounded]. Qed.
Lemma eph_array_matrix_bounded ax cap root target n L A R :
  (forall a b, bounded (ax a b)) -> bounded (eph_array_matrix ax cap root target n L A R).
Proof.
  intro Hax. unfold eph_array_matrix. repeat first [apply arithmetic_bounded_and |
    apply B_Rel2 | apply field_formula_bounded | apply eph_rows_formula_bounded, Hax |
    apply eph_last_formula_bounded].
Qed.
Lemma eph_proof_formula_bounded ax cap root target :
  (forall a b, bounded (ax a b)) -> bounded (eph_proof_formula ax cap root target).
Proof. intro Hax. apply arithmetic_bounded_and; [apply B_Rel2|].
  apply bounded_exists_bounded, eph_exists_bounded, eph_array_matrix_bounded, Hax. Qed.

Print Assumptions eph_proof_formula_bounded.
