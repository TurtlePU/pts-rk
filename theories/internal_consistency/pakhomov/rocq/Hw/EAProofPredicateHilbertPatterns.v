(** Numeric semantics of the fixed tree-context compiler, including arbitrary
    code holes.  Typed-hole hypotheses are required only when identifying a
    context with a particular decoded syntax tree. *)
From Stdlib Require Import NArith.NArith.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess ArithmeticGraphs
  ArithmeticSemantics TraceFormulas EAProofSyntaxV1 EAProofSyntaxAtoms
  EAProofSyntaxAtomsCorrect EAProofSyntaxTree EAProofSyntaxPatterns
  EAProofSyntaxPatternSemantics
  EAProofPredicateHilbertSyntax.
Unset Implicit Arguments.
Open Scope N_scope.

(** Reuse the common pattern semantics; rule-specific names are aliases. *)
Definition eph_pattern_value := eap_pattern_relation.
Definition eph_pattern_value_ext := @eap_pattern_relation_ext.
Definition eph_pattern_denote := @eap_pattern_denote.

Definition eph_imp_relation a b c := eph_pattern_value eph_imp_pattern (eph_two a b) (fun _ => 0) c.
Definition eph_all_relation a c := eph_pattern_value eph_all_pattern (fun _ => a) (fun _ => 0) c.
Definition eph_ax_relation a c := eph_pattern_value eph_ax_pattern (fun _ => a) (fun _ => 0) c.
Definition eph_cons_relation a r d c :=
  eph_pattern_value eph_cons_pattern (eph_three a r d) (fun _ => 0) c.

Lemma eph_imp_numeric rho a b c : formula_denote rho (eph_imp_formula a b c) <->
  eph_imp_relation (term_denote rho a) (term_denote rho b) (term_denote rho c).
Proof. apply eph_pattern_denote. Qed.
Lemma eph_all_numeric rho a c : formula_denote rho (eph_all_formula a c) <->
  eph_all_relation (term_denote rho a) (term_denote rho c).
Proof. apply eph_pattern_denote. Qed.
Lemma eph_ax_numeric rho a c : formula_denote rho (eph_ax_formula a c) <->
  eph_ax_relation (term_denote rho a) (term_denote rho c).
Proof. apply eph_pattern_denote. Qed.
Lemma eph_cons_numeric rho a r d c : formula_denote rho (eph_cons_formula a r d c) <->
  eph_cons_relation (term_denote rho a) (term_denote rho r) (term_denote rho d) (term_denote rho c).
Proof. apply eph_pattern_denote. Qed.

Lemma eph_mp_numeric rho i j c : formula_denote rho (eph_mp_formula i j c) <->
  term_denote rho c = eph_code (enc_justification
    (MP (N.to_nat (term_denote rho i)) (N.to_nat (term_denote rho j)))).
Proof. apply eph_mp_correct; symmetry; apply N2Nat.id. Qed.
Lemma eph_gen_numeric rho i c : formula_denote rho (eph_gen_formula i c) <->
  term_denote rho c = eph_code (enc_justification (Gen (N.to_nat (term_denote rho i)))).
Proof. apply eph_gen_correct; symmetry; apply N2Nat.id. Qed.

Lemma eph_imp_relation_correct p q c :
  eph_imp_relation (eph_code (enc_formula p)) (eph_code (enc_formula q)) c <->
  c = eph_code (enc_formula (Imp p q)).
Proof.
  pose (rho := fun i => match i with O => eph_code (enc_formula p) |
    S O => eph_code (enc_formula q) | _ => c end).
  change (eph_imp_relation (term_denote rho (Var 0)) (term_denote rho (Var 1))
    (term_denote rho (Var 2)) <-> term_denote rho (Var 2) = eph_code (enc_formula (Imp p q))).
  rewrite <- eph_imp_numeric. apply eph_imp_correct; reflexivity.
Qed.
Lemma eph_all_relation_correct p c : eph_all_relation (eph_code (enc_formula p)) c <->
  c = eph_code (enc_formula (All p)).
Proof.
  pose (rho := eph_two (eph_code (enc_formula p)) c).
  change (eph_all_relation (term_denote rho (Var 0)) (term_denote rho (Var 1)) <->
    term_denote rho (Var 1) = eph_code (enc_formula (All p))).
  rewrite <- eph_all_numeric. apply eph_all_correct; reflexivity.
Qed.
Lemma eph_ax_relation_correct tag c : eph_ax_relation (eph_code (enc_axiom tag)) c <->
  c = eph_code (enc_justification (Ax tag)).
Proof.
  pose (rho := eph_two (eph_code (enc_axiom tag)) c).
  change (eph_ax_relation (term_denote rho (Var 0)) (term_denote rho (Var 1)) <->
    term_denote rho (Var 1) = eph_code (enc_justification (Ax tag))).
  rewrite <- eph_ax_numeric. apply eph_ax_correct; reflexivity.
Qed.

Lemma eph_cons_relation_correct p why rest c :
  eph_cons_relation (eph_code (enc_formula p)) (eph_code (enc_justification why))
    (eph_code (enc_proof rest)) c <->
  c = eph_code (enc_proof (cons (Line p why) rest)).
Proof.
  unfold eph_cons_relation, eph_pattern_value.
  change (eap_pattern_relation eph_cons_pattern
    (fun i => eph_code (match i with O => enc_formula p |
      S O => enc_justification why | _ => enc_proof rest end))
    (fun _ => N.of_nat 0) c <-> c = eph_code (enc_proof (cons (Line p why) rest))).
  apply eap_pattern_relation_correct.
Qed.

Print Assumptions eph_pattern_denote.
Print Assumptions eph_imp_relation_correct.
Print Assumptions eph_all_relation_correct.
Print Assumptions eph_ax_relation_correct.
