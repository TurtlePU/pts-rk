(** The exact HNumeral tag/claim clause, using the expanded numeral graph. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess
  ArithmeticGraphs ArithmeticSemantics TraceFormulas EAProofSyntaxAtoms
  EAProofSyntaxPatterns EAProofSyntaxH EAProofSyntaxHCorrect EAProofSyntaxHConstructors
  EAProofPredicateHilbertBindings EAProofPredicateDirectAxioms EAProofPredicateNumeral.
Set Implicit Arguments.
Open Scope N_scope.

Definition eap_hnum_tag_pattern := eap_pat_tag 18 (EAPNatural 0).
Definition eap_hnum_tag_formula n a :=
  eap_pattern_formula eap_hnum_tag_pattern (fun _ => eap_literal 4) (fun _ => n) a.
Definition eap_hnum_ex_pattern := eap_pat_ex (EAPCode 0).
Definition eap_hnum_ex_formula c out := eap_unary_formula eap_hnum_ex_pattern c out.
Definition eap_hnum_matrix a c n d :=
  And (eap_numeral_formula n d)
    (And (eap_hnum_tag_formula n a) (eap_hnum_ex_formula d c)).
Definition eap_hnum_axiom_formula a c := eph_exists 2 (add a c)
  (eap_hnum_matrix (eph_lift 2 a) (eph_lift 2 c) (Var 1) (Var 0)).

Lemma eap_hnum_matrix_bounded a c n d : bounded (eap_hnum_matrix a c n d).
Proof. apply arithmetic_bounded_and; [apply eap_numeral_bounded |].
  apply arithmetic_bounded_and; apply eap_pattern_bounded. Qed.
Lemma eap_hnum_axiom_bounded a c : bounded (eap_hnum_axiom_formula a c).
Proof. apply eph_exists_bounded, eap_hnum_matrix_bounded. Qed.

Lemma eap_hnum_tag_denote rho n a :
  formula_denote rho (eap_hnum_tag_formula n a) <->
  term_denote rho a = word_code (tree_bits (enc_axiom (HNumeral (N.to_nat (term_denote rho n))))).
Proof.
  apply (@eap_pattern_correct rho eap_hnum_tag_pattern (fun _ => eap_literal 4) (fun _ => n)
    (fun _ => Atom 0) (fun _ => N.to_nat (term_denote rho n)) a);
    [reflexivity | intro i; now rewrite N2Nat.id].
Qed.

Lemma eap_hnum_matrix_denote rho a c n d :
  formula_denote rho (eap_hnum_matrix a c n d) <->
  term_denote rho d = eap_numeral_code (N.to_nat (term_denote rho n)) /\
  term_denote rho a = word_code (tree_bits (enc_axiom (HNumeral (N.to_nat (term_denote rho n))))) /\
  eap_u_relation eap_hnum_ex_pattern (term_denote rho d) (term_denote rho c).
Proof.
  unfold eap_hnum_matrix, eap_hnum_ex_formula. do 2 (rewrite conjunction_denote by (apply bounded_formula_denote_dec;
    first [apply eap_numeral_bounded | apply eap_pattern_bounded |
      apply arithmetic_bounded_and; apply eap_pattern_bounded])).
  rewrite eap_numeral_correct, eap_hnum_tag_denote, eap_unary_denote. reflexivity.
Qed.

Lemma eap_hnum_values rho a c :
  formula_denote rho (eap_hnum_axiom_formula a c) <->
  exists n d, n <= term_denote rho a + term_denote rho c /\ d <= term_denote rho a + term_denote rho c /\
    d = eap_numeral_code (N.to_nat n) /\
    term_denote rho a = word_code (tree_bits (enc_axiom (HNumeral (N.to_nat n)))) /\
    eap_u_relation eap_hnum_ex_pattern d (term_denote rho c).
Proof.
  unfold eap_hnum_axiom_formula. rewrite eph_exists_denote by apply eap_hnum_matrix_bounded.
  cbn [eph_witnesses]. setoid_rewrite eap_hnum_matrix_denote.
  cbn [term_denote add arithmetic_fn2 eph_lift extend_valuation]. repeat setoid_rewrite term_denote_lift.
  split.
  - intros (n & Hn & d & Hd & Hcode & Htag & Hex). exists n, d. auto.
  - intros (n & d & Hn & Hd & Hcode & Htag & Hex). exists n. split; [exact Hn |]. exists d. auto.
Qed.

Lemma eap_hnum_index_bound n : N.of_nat n <= word_code (tree_bits (enc_axiom (HNumeral n))).
Proof.
  rewrite <- N.compare_le_iff, N2Nat.inj_compare, Nat.compare_le_iff, Nat2N.id.
  pose proof (tree_code_atom_bound (enc_axiom (HNumeral n))) as H.
  change (n <= Pos.to_nat (tree_code (enc_axiom (HNumeral n))))%nat.
  cbn [enc_axiom tree_max_atom] in H. pose proof (Nat.le_max_r 18 n). cbn [enc_axiom]. lia.
Qed.
Lemma eap_hnum_claim_bound n : eap_numeral_code n <
  word_code (tree_bits (enc_formula (Ex (numeral n)))).
Proof. apply eap_subtree_right_strict, EAPSubRight, EAPSubRight, EAPSubSelf. Qed.

Theorem eap_hnum_axiom_correct rho a c :
  formula_denote rho (eap_hnum_axiom_formula a c) <->
  exists n, term_denote rho a = word_code (tree_bits (enc_axiom (HNumeral n))) /\
    term_denote rho c = word_code (tree_bits (enc_formula (Ex (numeral n)))).
Proof.
  rewrite eap_hnum_values. split.
  - intros (n & d & Hn & Hd & Hcode & Htag & Hex). exists (N.to_nat n).
    split; [exact Htag |]. rewrite Hcode in Hex.
    apply eap_u_relation_correct in Hex. exact Hex.
  - intros (n & Htag & Hclaim). exists (N.of_nat n), (eap_numeral_code n).
    rewrite Nat2N.id. pose proof (eap_hnum_index_bound n) as Hn.
    pose proof (eap_hnum_claim_bound n) as Hc. rewrite <- Htag in Hn. rewrite <- Hclaim in Hc.
    split; [lia |]. split; [lia |]. split; [reflexivity |]. split; [exact Htag |].
    apply eap_u_relation_correct. exact Hclaim.
Qed.

Example eap_hnum_axiom_template_delta0 : delta0b TEA (eap_hnum_axiom_formula (Var 0) (Var 1)) = true.
Proof. reflexivity. Qed.
Example eap_hnum_axiom_template_scoped : scoped 2 (eap_hnum_axiom_formula (Var 0) (Var 1)) = true.
Proof. reflexivity. Qed.
Print Assumptions eap_hnum_axiom_correct.
Print Assumptions eap_hnum_axiom_template_delta0.
Print Assumptions eap_hnum_axiom_template_scoped.
