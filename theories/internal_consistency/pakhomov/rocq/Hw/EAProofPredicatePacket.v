(** The frozen version-one THFinite contradiction packet wrapper.  This is a
    literal arithmetic formula, composed with the bounded proof-list graph. *)
From Stdlib Require Import NArith.NArith Lia.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec ProofCode
  BitAccess ArithmeticGraphs ArithmeticSemantics TraceFormulas
  EAProofSyntaxPatterns EAProofPredicateHilbertSyntax EAProofPredicateHilbertCorrect
  EAProofPredicateHilbertArraySyntax EAProofPredicateHilbert.
Unset Implicit Arguments.
Open Scope N_scope.

Definition eph_packet_pattern := EAPFork (EAPFixed (Atom wire_version))
  (EAPFork (EAPFixed (enc_theory THFinite))
    (EAPFork (EAPFixed (enc_formula contradiction)) (EAPCode 0))).
Definition eph_packet_formula root code :=
  eap_pattern_formula eph_packet_pattern (fun _ => root) (fun _ => zero) code.
Definition eph_counterproof_formula ax code := bounded_exists code
  (And (eph_packet_formula (Var 0) (ren_term S code))
    (eph_proof_formula ax (ren_term S code) (Var 0) (eap_literal (eph_code (enc_formula contradiction))))).

Lemma eph_packet_formula_bounded root code : bounded (eph_packet_formula root code).
Proof. apply eap_pattern_bounded. Qed.
Lemma eph_counterproof_bounded ax code : (forall a c, bounded (ax a c)) ->
  bounded (eph_counterproof_formula ax code).
Proof. intro Hax. apply bounded_exists_bounded, arithmetic_bounded_and;
  [apply eph_packet_formula_bounded|apply eph_proof_formula_bounded, Hax]. Qed.

Lemma eph_packet_formula_correct rho root code d :
  term_denote rho root = eph_code (enc_proof d) ->
  (formula_denote rho (eph_packet_formula root code) <->
    term_denote rho code = encode_packet_code (Packet THFinite contradiction d)).
Proof.
  intro Hroot. exact (@eap_pattern_correct rho eph_packet_pattern (fun _ => root)
    (fun _ => zero) (fun _ => enc_proof d) (fun _ => 0%nat) code
    ltac:(intro i; exact Hroot) ltac:(reflexivity)).
Qed.

Lemma eph_packet_proof_bound d :
  eph_code (enc_proof d) <= encode_packet_code (Packet THFinite contradiction d).
Proof.
  pose proof (eph_fork_code_bound (enc_formula contradiction) (enc_proof d)) as [_ H1].
  pose proof (eph_fork_code_bound (enc_theory THFinite)
    (Fork (enc_formula contradiction) (enc_proof d))) as [_ H2].
  pose proof (eph_fork_code_bound (Atom wire_version)
    (Fork (enc_theory THFinite) (Fork (enc_formula contradiction) (enc_proof d)))) as [_ H3].
  change (eph_code (enc_proof d) <= eph_code (enc_packet (Packet THFinite contradiction d))).
  eapply N.le_trans; [apply N.lt_le_incl; exact H1|].
  eapply N.le_trans; [apply N.lt_le_incl; exact H2|].
  apply N.lt_le_incl. exact H3.
Qed.

Section AxiomInterface.
Variable ax : term -> term -> formula.
Hypothesis ax_bounded : forall a c, bounded (ax a c).
Hypothesis ax_correct : forall rho a c, formula_denote rho (ax a c) <->
  eph_axiom_relation (term_denote rho a) (term_denote rho c).

Theorem eph_counterproof_correct rho code :
  formula_denote rho (eph_counterproof_formula ax code) <->
    check_h_contradiction_code (term_denote rho code) = true.
Proof.
  unfold eph_counterproof_formula. rewrite bounded_exists_denote by
    (intros; apply bounded_formula_denote_dec, arithmetic_bounded_and;
      [apply eph_packet_formula_bounded|apply eph_proof_formula_bounded, ax_bounded]).
  setoid_rewrite conjunction_denote at 1; [|apply bounded_formula_denote_dec, eph_packet_formula_bounded|
    apply bounded_formula_denote_dec, eph_proof_formula_bounded, ax_bounded].
  split.
  - intros (root & Hroot & Hpacket & Hproof).
    apply (proj1 (eph_proof_formula_correct ax ax_bounded ax_correct _ _ _ _ contradiction
      (eap_literal_denote _ _))) in Hproof.
    destruct Hproof as [d [Ed [Hbound Hcheck]]].
    apply (proj1 (eph_packet_formula_correct _ _ _ d Ed)) in Hpacket.
    rewrite term_denote_lift in Hpacket. rewrite Hpacket.
    unfold check_h_contradiction_code. now rewrite check_code_encode.
  - intro Hcheck. apply accepted_code_witness in Hcheck as [d [Hcode Hd]].
    exists (eph_code (enc_proof d)). split; [rewrite Hcode; apply eph_packet_proof_bound|]. split.
    + apply (proj2 (eph_packet_formula_correct
        (extend_valuation (eph_code (enc_proof d)) rho) (Var 0) (ren_term S code) d eq_refl)).
      rewrite term_denote_lift. exact Hcode.
    + apply (proj2 (eph_proof_formula_correct ax ax_bounded ax_correct _ _ _ _ contradiction
        (eap_literal_denote _ _))).
      exists d. split; [reflexivity|]. split; [|exact Hd].
      rewrite term_denote_lift, Hcode. apply eph_packet_proof_bound.
Qed.

End AxiomInterface.
Print Assumptions eph_counterproof_bounded.
Print Assumptions eph_counterproof_correct.
