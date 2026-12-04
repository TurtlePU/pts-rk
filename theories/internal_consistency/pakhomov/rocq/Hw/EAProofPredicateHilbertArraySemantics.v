(** Standard-N meaning of the complete bounded chronological-array formula.
    The axiom parameter will be instantiated by the exact guarded tag graph. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess
  ArithmeticGraphs ArithmeticSemantics TraceFormulas EAProofSyntaxPatterns
  EAProofSyntaxH EAProofSyntaxHCorrect EAProofPredicateHilbertSyntax
  EAProofPredicateHilbertBindings EAProofPredicateHilbertPatterns
  EAProofPredicateHilbertRules EAProofPredicateHilbertCorrect
  EAProofPredicateHilbertSemantics EAProofPredicateHilbertArrays
  EAProofPredicateHilbertArraySyntax.
Unset Implicit Arguments.
Open Scope N_scope.

Section AxiomInterface.
Variable ax : term -> term -> formula.
Hypothesis ax_bounded : forall a c, bounded (ax a c).
Hypothesis ax_correct : forall rho a c, formula_denote rho (ax a c) <->
  eph_axiom_relation (term_denote rho a) (term_denote rho c).

Local Ltac eph_array_bound := repeat first
  [apply arithmetic_bounded_and | apply field_formula_bounded | apply eap_h_diagram_bounded
  | apply eph_cons_bounded | apply eph_rule_bounded, ax_bounded | apply B_Rel2 | apply B_Eq
  | apply eph_row_matrix_bounded, ax_bounded | apply eph_row_formula_bounded, ax_bounded
  | apply eph_rows_formula_bounded, ax_bounded | apply eph_last_formula_bounded
  | apply eph_array_matrix_bounded, ax_bounded | apply eph_exists_bounded
  | apply bounded_exists_bounded | apply B_Imp].

Lemma eph_row_matrix_denote rho cap L A R w i s t c r :
  formula_denote rho (eph_row_matrix ax cap L A R w i s t c r) <->
  term_denote rho s = field_at (N.to_nat (term_denote rho w)) (term_denote rho L) (N.to_nat (term_denote rho i)) /\
  term_denote rho t = field_at (N.to_nat (term_denote rho w)) (term_denote rho L) (S (N.to_nat (term_denote rho i))) /\
  term_denote rho c = field_at (N.to_nat (term_denote rho w)) (term_denote rho A) (N.to_nat (term_denote rho i)) /\
  term_denote rho r = field_at (N.to_nat (term_denote rho w)) (term_denote rho R) (N.to_nat (term_denote rho i)) /\
  eap_h_formula_valid (term_denote rho c) /\
  eph_cons_relation (term_denote rho c) (term_denote rho r) (term_denote rho t) (term_denote rho s) /\
  eph_rule_values (term_denote rho cap) (term_denote rho A) (N.to_nat (term_denote rho w))
    (term_denote rho i) (term_denote rho c) (term_denote rho r).
Proof.
  unfold eph_row_matrix. do 6 (rewrite conjunction_denote by (apply bounded_formula_denote_dec; eph_array_bound)).
  rewrite !field_formula_access, eap_h_formula_correct, eph_cons_numeric,
    (eph_rule_denote ax ax_bounded ax_correct).
  cbn [term_denote succ arithmetic_fn1]. rewrite N2Nat.inj_succ. reflexivity.
Qed.

Theorem eph_row_formula_denote rho cap L A R w i :
  formula_denote rho (eph_row_formula ax cap L A R w i) <->
  eph_row_values (term_denote rho cap) (term_denote rho L) (term_denote rho A)
    (term_denote rho R) (N.to_nat (term_denote rho w)) (N.to_nat (term_denote rho i)).
Proof.
  unfold eph_row_formula. rewrite eph_exists_denote by (apply eph_row_matrix_bounded, ax_bounded).
  cbn [eph_witnesses]. setoid_rewrite eph_row_matrix_denote.
  cbn [eph_lift term_denote extend_valuation]. repeat setoid_rewrite term_denote_lift.
  unfold eph_row_values. rewrite N2Nat.id. split.
  - intros (s & Hs & t & Ht & c & Hc & r & Hr & Es & Et & Ec & Er & H).
    subst s t c r. auto.
  - intros [Hs [Ht [Hc [Hr H]]]].
    exists (field_at (N.to_nat (term_denote rho w)) (term_denote rho L) (N.to_nat (term_denote rho i))).
    split; [exact Hs|].
    exists (field_at (N.to_nat (term_denote rho w)) (term_denote rho L) (S (N.to_nat (term_denote rho i)))).
    split; [exact Ht|].
    exists (field_at (N.to_nat (term_denote rho w)) (term_denote rho A) (N.to_nat (term_denote rho i))).
    split; [exact Hc|].
    exists (field_at (N.to_nat (term_denote rho w)) (term_denote rho R) (N.to_nat (term_denote rho i))).
    repeat split; try assumption; try reflexivity; tauto.
Qed.

Lemma eph_N_strict i n : N.succ i <= n <-> (N.to_nat i < N.to_nat n)%nat.
Proof. rewrite <- (N2Nat.id n) at 1. apply eph_strict_reference. Qed.

Theorem eph_rows_formula_denote rho cap L A R w n :
  formula_denote rho (eph_rows_formula ax cap L A R w n) <->
  forall i, (i < N.to_nat (term_denote rho n))%nat ->
    eph_row_values (term_denote rho cap) (term_denote rho L) (term_denote rho A)
      (term_denote rho R) (N.to_nat (term_denote rho w)) i.
Proof.
  unfold eph_rows_formula. rewrite bounded_forall_denote.
  cbn [formula_denote]. setoid_rewrite eph_row_formula_denote.
  cbn [formula_denote term_denote succ le arithmetic_fn1 extend_valuation].
  repeat setoid_rewrite term_denote_lift. split.
  - intros H i Hi. specialize (H (N.of_nat i)). rewrite Nat2N.id in H.
    assert (Hs : N.succ (N.of_nat i) <= term_denote rho n).
    { apply eph_N_strict. now rewrite Nat2N.id. }
    apply H; [lia|exact Hs].
  - intros H i Hi Hsucc. apply H. now apply eph_N_strict in Hsucc.
Qed.

Lemma eph_last_formula_denote rho A w n target :
  formula_denote rho (eph_last_formula A w n target) <->
  exists last, last <= term_denote rho n /\ N.succ last = term_denote rho n /\
    term_denote rho target = field_at (N.to_nat (term_denote rho w)) (term_denote rho A) (N.to_nat last).
Proof.
  unfold eph_last_formula. rewrite bounded_exists_denote by
    (intros; apply bounded_formula_denote_dec; eph_array_bound).
  setoid_rewrite conjunction_denote at 1; [|apply bounded_formula_denote_dec, B_Eq|
    apply bounded_formula_denote_dec, field_formula_bounded].
  setoid_rewrite field_formula_access.
  cbn [formula_denote term_denote succ arithmetic_fn1 extend_valuation].
  repeat setoid_rewrite term_denote_lift. reflexivity.
Qed.

Lemma eph_last_index n A width target :
  (exists last, last <= n /\ N.succ last = n /\ target = field_at width A (N.to_nat last)) <->
  1 <= n /\ field_at width A (N.to_nat n - 1) = target.
Proof.
  split.
  - intros [last [Hlast [<- Htarget]]]. rewrite N2Nat.inj_succ. cbn [Nat.sub].
    rewrite Nat.sub_0_r. split; [lia|symmetry; exact Htarget].
  - intros [Hn Htarget]. exists (N.pred n).
    assert (Hsucc : N.succ (N.pred n) = n) by lia.
    split; [lia|]. split; [exact Hsucc|].
    rewrite <- Hsucc, N2Nat.inj_succ in Htarget.
    cbn [Nat.sub] in Htarget. rewrite Nat.sub_0_r in Htarget. symmetry; exact Htarget.
Qed.

Theorem eph_array_matrix_denote rho cap root target n L A R :
  formula_denote rho (eph_array_matrix ax cap root target n L A R) <->
  (0 < N.to_nat (term_denote rho n))%nat /\
  field_at (eph_array_width (term_denote rho cap)) (term_denote rho L) 0 = term_denote rho root /\
  field_at (eph_array_width (term_denote rho cap)) (term_denote rho L) (N.to_nat (term_denote rho n)) = eph_code (Atom 0) /\
  (forall i, (i < N.to_nat (term_denote rho n))%nat ->
    eph_row_values (term_denote rho cap) (term_denote rho L) (term_denote rho A)
      (term_denote rho R) (eph_array_width (term_denote rho cap)) i) /\
  field_at (eph_array_width (term_denote rho cap)) (term_denote rho A)
    (N.to_nat (term_denote rho n)-1) = term_denote rho target.
Proof.
  unfold eph_array_matrix. do 4 (rewrite conjunction_denote by (apply bounded_formula_denote_dec; eph_array_bound)).
  rewrite !field_formula_access, eph_rows_formula_denote, eph_last_formula_denote,
    eph_last_index, eap_literal_denote.
  cbn [formula_denote term_denote one zero succ le arithmetic_fn1].
  fold eph_array_width.
  assert (Hpos : 1 <= term_denote rho n <-> (0 < N.to_nat (term_denote rho n))%nat).
  { change (N.succ 0 <= term_denote rho n <-> (N.to_nat 0 < N.to_nat (term_denote rho n))%nat).
    apply eph_N_strict. }
  rewrite Hpos. intuition.
Qed.

Theorem eph_proof_formula_denote rho cap root target :
  formula_denote rho (eph_proof_formula ax cap root target) <->
    eph_proof_values (term_denote rho cap) (term_denote rho root) (term_denote rho target).
Proof.
  unfold eph_proof_formula. rewrite conjunction_denote by
    (apply bounded_formula_denote_dec; eph_array_bound).
  rewrite bounded_exists_denote by (intros; apply bounded_formula_denote_dec; eph_array_bound).
  setoid_rewrite eph_exists_denote; [|apply eph_array_matrix_bounded, ax_bounded].
  cbn [eph_witnesses]. setoid_rewrite eph_array_matrix_denote.
  cbn [formula_denote term_denote eph_lift eph_array_capacity_term le exp2 mul succ arithmetic_fn1 arithmetic_fn2 extend_valuation].
  repeat setoid_rewrite term_denote_lift. fold eph_array_capacity.
  unfold eph_proof_values. split.
  - intros (Hroot & n & Hn & L & HL & A & HA & R & HR & Hpos & Hfirst & Hlast & Hrows & Htarget).
    exists (N.to_nat n),L,A,R. constructor; try assumption. now rewrite N2Nat.id.
  - intros (count & L & A & R & H). destruct H as [Hroot Hcount Hpos HL HA HR Hfirst Hlast Hrows Htarget].
    split; [exact Hroot|]. exists (N.of_nat count). split; [exact Hcount|].
    exists L. split; [exact HL|]. exists A. split; [exact HA|]. exists R. split; [exact HR|].
    rewrite Nat2N.id. auto.
Qed.

End AxiomInterface.

Print Assumptions eph_row_formula_denote.
Print Assumptions eph_rows_formula_denote.
Print Assumptions eph_array_matrix_denote.

Print Assumptions eph_proof_formula_denote.
