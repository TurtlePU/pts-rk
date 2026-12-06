(** Compositional guards for the literal chronological proof and packet
    predicates.  These proofs retain abstraction boundaries instead of
    expanding the entire nested axiom recognizer during reduction. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EAProofSyntaxPatterns EAProofSyntaxH EAProofSyntaxHGuards
  EAProofPredicateHilbertSyntax EAProofPredicateHilbertBindings
  EAProofPredicateHilbertRules EAProofPredicateHilbertArraySyntax
  EAProofPredicateContextGuards EAProofPredicatePacket.
Unset Implicit Arguments.

Lemma eph_imp_scoped n a b c : scoped_term n a = true -> scoped_term n b = true ->
  scoped_term n c = true -> scoped n (eph_imp_formula a b c) = true.
Proof. intros Ha Hb Hc. apply eap_pattern_scoped;
  [intros [|i]; assumption|reflexivity|exact Hc]. Qed.
Lemma eph_all_scoped n a c : scoped_term n a = true -> scoped_term n c = true ->
  scoped n (eph_all_formula a c) = true.
Proof. intros Ha Hc. apply eap_pattern_scoped; auto. Qed.
Lemma eph_ax_scoped n a c : scoped_term n a = true -> scoped_term n c = true ->
  scoped n (eph_ax_formula a c) = true.
Proof. intros Ha Hc. apply eap_pattern_scoped; auto. Qed.
Lemma eph_mp_scoped n i j c : scoped_term n i = true -> scoped_term n j = true ->
  scoped_term n c = true -> scoped n (eph_mp_formula i j c) = true.
Proof. intros Hi Hj Hc. apply eap_pattern_scoped;
  [reflexivity|intros [|k]; assumption|exact Hc]. Qed.
Lemma eph_gen_scoped n i c : scoped_term n i = true -> scoped_term n c = true ->
  scoped n (eph_gen_formula i c) = true.
Proof. intros Hi Hc. apply eap_pattern_scoped; auto. Qed.
Lemma eph_cons_scoped n a r d c : scoped_term n a = true -> scoped_term n r = true ->
  scoped_term n d = true -> scoped_term n c = true -> scoped n (eph_cons_formula a r d c) = true.
Proof. intros Ha Hr Hd Hc. apply eap_pattern_scoped;
  [intros [|[|i]]; assumption|reflexivity|exact Hc]. Qed.

Lemma eph_mp_matrix_scoped k A w n c r i j ai aj :
  scoped_term k A = true -> scoped_term k w = true -> scoped_term k n = true ->
  scoped_term k c = true -> scoped_term k r = true -> scoped_term k i = true ->
  scoped_term k j = true -> scoped_term k ai = true -> scoped_term k aj = true ->
  scoped k (eph_mp_matrix A w n c r i j ai aj) = true.
Proof.
  intros HA Hw Hn Hc Hr Hi Hj Hai Haj. unfold eph_mp_matrix, And, le, succ.
  cbn [scoped scoped_term].
  rewrite !field_formula_scoped, eph_mp_scoped, eph_imp_scoped by assumption.
  now rewrite ?HA, ?Hw, ?Hn, ?Hc, ?Hr, ?Hi, ?Hj, ?Hai, ?Haj.
Qed.
Lemma eph_gen_matrix_scoped k A w n c r i ai :
  scoped_term k A = true -> scoped_term k w = true -> scoped_term k n = true ->
  scoped_term k c = true -> scoped_term k r = true -> scoped_term k i = true ->
  scoped_term k ai = true -> scoped k (eph_gen_matrix A w n c r i ai) = true.
Proof.
  intros HA Hw Hn Hc Hr Hi Hai. unfold eph_gen_matrix, And, le, succ.
  cbn [scoped scoped_term].
  rewrite field_formula_scoped, eph_gen_scoped, eph_all_scoped by assumption.
  now rewrite ?HA, ?Hw, ?Hn, ?Hc, ?Hr, ?Hi, ?Hai.
Qed.
Lemma eph_mp_clause_scoped k cap A w n c r :
  scoped_term k cap = true -> scoped_term k A = true -> scoped_term k w = true ->
  scoped_term k n = true -> scoped_term k c = true -> scoped_term k r = true ->
  scoped k (eph_mp_clause cap A w n c r) = true.
Proof. intros. apply eph_exists_scoped; [assumption|]. apply eph_mp_matrix_scoped;
  try (rewrite eap_axiom_lift_scoped; assumption);
  cbn [scoped_term]; apply Nat.ltb_lt; lia. Qed.
Lemma eph_gen_clause_scoped k cap A w n c r :
  scoped_term k cap = true -> scoped_term k A = true -> scoped_term k w = true ->
  scoped_term k n = true -> scoped_term k c = true -> scoped_term k r = true ->
  scoped k (eph_gen_clause cap A w n c r) = true.
Proof. intros. apply eph_exists_scoped; [assumption|]. apply eph_gen_matrix_scoped;
  try (rewrite eap_axiom_lift_scoped; assumption);
  cbn [scoped_term]; apply Nat.ltb_lt; lia. Qed.
Lemma eph_ax_clause_scoped ax k cap c r :
  (forall n a b, scoped_term n a = true -> scoped_term n b = true -> scoped n (ax a b) = true) ->
  scoped_term k cap = true -> scoped_term k c = true -> scoped_term k r = true ->
  scoped k (eph_ax_clause ax cap c r) = true.
Proof.
  intros Hax Hcap Hc Hr. apply bounded_exists_scoped; [exact Hcap|].
  apply eap_guard_and_scoped; [apply Hax|apply eph_ax_scoped];
    rewrite ?arithmetic_scoped_lift; assumption || reflexivity.
Qed.
Lemma eph_rule_scoped ax k cap A w n c r :
  (forall n a b, scoped_term n a = true -> scoped_term n b = true -> scoped n (ax a b) = true) ->
  scoped_term k cap = true -> scoped_term k A = true -> scoped_term k w = true ->
  scoped_term k n = true -> scoped_term k c = true -> scoped_term k r = true ->
  scoped k (eph_rule_formula ax cap A w n c r) = true.
Proof. intros. unfold eph_rule_formula, Or; cbn [scoped].
  rewrite eph_ax_clause_scoped, eph_mp_clause_scoped, eph_gen_clause_scoped by assumption. reflexivity. Qed.

Section Language.
Variable ax : term -> term -> formula.
Hypothesis ax_language : forall a b, term_wf TEA a = true -> term_wf TEA b = true ->
  formula_wf TEA (ax a b) = true.

Lemma eph_row_matrix_language cap L A R w i s t c r :
  term_wf TEA cap = true -> term_wf TEA L = true -> term_wf TEA A = true ->
  term_wf TEA R = true -> term_wf TEA w = true -> term_wf TEA i = true ->
  term_wf TEA s = true -> term_wf TEA t = true -> term_wf TEA c = true ->
  term_wf TEA r = true -> formula_wf TEA (eph_row_matrix ax cap L A R w i s t c r) = true.
Proof.
  intros. unfold eph_row_matrix, eap_h_formula_graph, And; cbn [formula_wf].
  rewrite !field_formula_language, eap_h_diagram_language, eph_cons_language, eph_rule_language;
    try assumption; cbn [succ term_wf fn1_ok]; assumption || reflexivity.
Qed.
Lemma eph_row_formula_language cap L A R w i :
  term_wf TEA cap = true -> term_wf TEA L = true -> term_wf TEA A = true ->
  term_wf TEA R = true -> term_wf TEA w = true -> term_wf TEA i = true ->
  formula_wf TEA (eph_row_formula ax cap L A R w i) = true.
Proof. intros. apply eph_exists_language; [assumption|]. apply eph_row_matrix_language;
  rewrite ?eph_lift_language; assumption || reflexivity. Qed.
Lemma eph_rows_formula_language cap L A R w n :
  term_wf TEA cap = true -> term_wf TEA L = true -> term_wf TEA A = true ->
  term_wf TEA R = true -> term_wf TEA w = true -> term_wf TEA n = true ->
  formula_wf TEA (eph_rows_formula ax cap L A R w n) = true.
Proof.
  intros. apply bounded_forall_language; [assumption|]. cbn [formula_wf].
  rewrite eph_row_formula_language by (rewrite ?term_wf_ren; assumption || reflexivity).
  unfold le, succ; cbn. rewrite term_wf_ren; repeat match goal with H : ?x = true |- context[?x] => rewrite H end; reflexivity.
Qed.
Lemma eph_last_formula_language A w n target :
  term_wf TEA A = true -> term_wf TEA w = true -> term_wf TEA n = true ->
  term_wf TEA target = true -> formula_wf TEA (eph_last_formula A w n target) = true.
Proof.
  intros. apply bounded_exists_language; [assumption|]. unfold And; cbn [formula_wf].
  rewrite field_formula_language by (rewrite ?term_wf_ren; assumption || reflexivity).
  cbn [succ term_wf fn1_ok]. rewrite term_wf_ren; repeat match goal with H : ?x = true |- context[?x] => rewrite H end; reflexivity.
Qed.
Lemma eph_array_matrix_language cap root target n L A R :
  term_wf TEA cap = true -> term_wf TEA root = true -> term_wf TEA target = true ->
  term_wf TEA n = true -> term_wf TEA L = true -> term_wf TEA A = true -> term_wf TEA R = true ->
  formula_wf TEA (eph_array_matrix ax cap root target n L A R) = true.
Proof.
  intros. unfold eph_array_matrix, And; cbn [formula_wf].
  rewrite !field_formula_language, eph_rows_formula_language, eph_last_formula_language;
    try assumption; try apply eap_literal_language; cbn [le one zero succ formula_wf term_wf fn1_ok rel2_ok];
    repeat match goal with H : ?x = true |- context[?x] => rewrite H end; reflexivity.
Qed.
Lemma eph_proof_formula_language cap root target :
  term_wf TEA cap = true -> term_wf TEA root = true -> term_wf TEA target = true ->
  formula_wf TEA (eph_proof_formula ax cap root target) = true.
Proof.
  intros Hcap Hroot Htarget. apply eap_guard_and_language.
  - cbn. now rewrite Hroot,Hcap.
  - apply bounded_exists_language; [exact Hcap|]. apply eph_exists_language.
    + unfold eph_array_capacity_term, exp2, mul, succ; cbn. now rewrite term_wf_ren,Hcap.
    + apply eph_array_matrix_language; rewrite ?eph_lift_language; assumption || reflexivity.
Qed.
Lemma eph_counterproof_language code : term_wf TEA code = true ->
  formula_wf TEA (eph_counterproof_formula ax code) = true.
Proof.
  intro Hcode. apply bounded_exists_language; [exact Hcode|]. apply eap_guard_and_language.
  - apply eap_pattern_language; try reflexivity. rewrite term_wf_ren; repeat match goal with H : ?x = true |- context[?x] => rewrite H end; reflexivity.
  - apply eph_proof_formula_language; [now rewrite term_wf_ren|reflexivity|apply eap_literal_language].
Qed.
End Language.

Section Scope.
Variable ax : term -> term -> formula.
Hypothesis ax_scoped : forall n a b, scoped_term n a = true -> scoped_term n b = true ->
  scoped n (ax a b) = true.

Lemma eph_row_matrix_scoped k cap L A R w i s t c r :
  scoped_term k cap = true -> scoped_term k L = true -> scoped_term k A = true ->
  scoped_term k R = true -> scoped_term k w = true -> scoped_term k i = true ->
  scoped_term k s = true -> scoped_term k t = true -> scoped_term k c = true ->
  scoped_term k r = true -> scoped k (eph_row_matrix ax cap L A R w i s t c r) = true.
Proof.
  intros. unfold eph_row_matrix, eap_h_formula_graph, And; cbn [scoped].
  rewrite !field_formula_scoped, eap_h_diagram_scoped, eph_cons_scoped, eph_rule_scoped;
    try assumption; cbn [succ scoped_term]; assumption || reflexivity.
Qed.
Lemma eph_row_formula_scoped k cap L A R w i :
  scoped_term k cap = true -> scoped_term k L = true -> scoped_term k A = true ->
  scoped_term k R = true -> scoped_term k w = true -> scoped_term k i = true ->
  scoped k (eph_row_formula ax cap L A R w i) = true.
Proof. intros. apply eph_exists_scoped; [assumption|]. apply eph_row_matrix_scoped;
  try (rewrite eap_axiom_lift_scoped; assumption);
  cbn [scoped_term]; apply Nat.ltb_lt; lia. Qed.
Lemma eph_rows_formula_scoped k cap L A R w n :
  scoped_term k cap = true -> scoped_term k L = true -> scoped_term k A = true ->
  scoped_term k R = true -> scoped_term k w = true -> scoped_term k n = true ->
  scoped k (eph_rows_formula ax cap L A R w n) = true.
Proof.
  intros. apply bounded_forall_scoped; [assumption|]. cbn [scoped].
  rewrite eph_row_formula_scoped by (rewrite ?arithmetic_scoped_lift; assumption || reflexivity).
  unfold le, succ; cbn. rewrite arithmetic_scoped_lift; repeat match goal with H : ?x = true |- context[?x] => rewrite H end; reflexivity.
Qed.
Lemma eph_last_formula_scoped k A w n target :
  scoped_term k A = true -> scoped_term k w = true -> scoped_term k n = true ->
  scoped_term k target = true -> scoped k (eph_last_formula A w n target) = true.
Proof.
  intros. apply bounded_exists_scoped; [assumption|]. unfold And; cbn [scoped].
  rewrite field_formula_scoped by (rewrite ?arithmetic_scoped_lift; assumption || reflexivity).
  cbn [succ scoped_term]. rewrite arithmetic_scoped_lift; repeat match goal with H : ?x = true |- context[?x] => rewrite H end; reflexivity.
Qed.
Lemma eph_array_matrix_scoped k cap root target n L A R :
  scoped_term k cap = true -> scoped_term k root = true -> scoped_term k target = true ->
  scoped_term k n = true -> scoped_term k L = true -> scoped_term k A = true -> scoped_term k R = true ->
  scoped k (eph_array_matrix ax cap root target n L A R) = true.
Proof.
  intros. unfold eph_array_matrix, And; cbn [scoped].
  rewrite !field_formula_scoped, eph_rows_formula_scoped, eph_last_formula_scoped;
    try assumption; try apply eap_literal_scoped; cbn [le one zero succ scoped scoped_term];
    repeat match goal with H : ?x = true |- context[?x] => rewrite H end; reflexivity.
Qed.
Lemma eph_proof_formula_scoped k cap root target :
  scoped_term k cap = true -> scoped_term k root = true -> scoped_term k target = true ->
  scoped k (eph_proof_formula ax cap root target) = true.
Proof.
  intros Hcap Hroot Htarget. apply eap_guard_and_scoped.
  - cbn. now rewrite Hroot,Hcap.
  - apply bounded_exists_scoped; [exact Hcap|]. apply eph_exists_scoped.
    + unfold eph_array_capacity_term, exp2, mul, succ; cbn. now rewrite arithmetic_scoped_lift,Hcap.
    + replace (S k+3)%nat with (k+4)%nat by lia.
      apply eph_array_matrix_scoped; try (rewrite eap_axiom_lift_scoped; assumption);
        cbn [scoped_term]; apply Nat.ltb_lt; lia.
Qed.
Lemma eph_counterproof_scoped k code : scoped_term k code = true ->
  scoped k (eph_counterproof_formula ax code) = true.
Proof.
  intro Hcode. apply bounded_exists_scoped; [exact Hcode|]. apply eap_guard_and_scoped.
  - apply eap_pattern_scoped; try reflexivity. rewrite arithmetic_scoped_lift; repeat match goal with H : ?x = true |- context[?x] => rewrite H end; reflexivity.
  - apply eph_proof_formula_scoped;
      [now rewrite arithmetic_scoped_lift|reflexivity|apply eap_literal_scoped].
Qed.
End Scope.

Print Assumptions eph_counterproof_language.
Print Assumptions eph_counterproof_scoped.
