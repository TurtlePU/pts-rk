(** Completed forward translation for the original EA and H checkers.
    H arithmetic, EA algebra and all three exact EA trace-coding facts use
    direct native proofs over arbitrary models of the original theories.
    Classical reasoning is an explicit Prop argument, erased by extraction.
    The fallback is exhaustive decidable proof search, with no efficiency
    claim. Optional candidates only accelerate the unchanged target checker. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Hilbert Theories ProofCode HSetSemantics
  EAInterpretation FullNATInterpretation CertifiedProofSearch CertifiedCandidateSearch
  EAHForwardTheorems HNativeFullNatSuppliers.
Unset Implicit Arguments.

Theorem ea_h_superexp_conservation (classic : h_classical) :
  margin_conservation ea_superexp_translation full_nat_translation.
Proof.
  exact (ea_to_h_finite_margin classic (hn_full_nat_add_laws classic)
    (hn_full_nat_mul_laws classic) (hn_full_nat_exp_laws classic)).
Qed.

Theorem ea_h_double_superexp_conservation (classic : h_classical) phi :
  pi1_pred_sentenceb phi = true ->
  Provable TEA (ea_double_superexp_translation phi) ->
  Provable TH (full_nat_translation 0 phi).
Proof.
  exact (ea_to_h_full_nat classic (hn_full_nat_add_laws classic)
    (hn_full_nat_mul_laws classic) (hn_full_nat_exp_laws classic) phi).
Qed.

Definition full_nat_constant (_ : nat) phi := full_nat_translation 0 phi.

Theorem ea_h_double_superexp_family (classic : h_classical) :
  margin_conservation ea_double_superexp_translation full_nat_constant.
Proof.
  intros phi Hphi Hproof. exists 0.
  exact (ea_h_double_superexp_conservation classic phi Hphi Hproof).
Qed.

Definition translate_ea_s (classic : h_classical) phi
    (cert : proof_data axiom_tag) (candidates : list (nat * proof_data axiom_tag)) :
    option (CheckedFamily TH (fun n => full_nat_translation n phi)) :=
  @seeded_conservation_search ea_superexp_translation full_nat_translation
    (ea_h_superexp_conservation classic) phi cert candidates.

(** A 2S result has the canonical public margin zero. The proof and its
    numerical packet code are preserved exactly. *)
Definition full_nat_zero_result phi
    (result : CheckedFamily TH (fun n => full_nat_constant n phi)) :
    CheckedFamily TH (fun n => full_nat_constant n phi) :=
  {| checked_margin := 0;
     family_checked := family_checked result;
     family_code := family_code result;
     family_code_exact := family_code_exact result |}.

Definition translate_ea_2s (classic : h_classical) phi
    (cert : proof_data axiom_tag) (candidates : list (nat * proof_data axiom_tag)) :
    option (CheckedFamily TH (fun n => full_nat_constant n phi)) :=
  match @seeded_conservation_search ea_double_superexp_translation full_nat_constant
      (ea_h_double_superexp_family classic) phi cert candidates with
  | Some result => Some (full_nat_zero_result phi result)
  | None => None
  end.

Theorem translate_ea_s_total classic phi cert candidates :
  pi1_pred_sentenceb phi = true ->
  check_proof TEA cert (ea_superexp_translation phi) = true ->
  exists result, translate_ea_s classic phi cert candidates = Some result.
Proof. apply seeded_conservation_search_total. Qed.

Theorem translate_ea_2s_total classic phi cert candidates :
  pi1_pred_sentenceb phi = true ->
  check_proof TEA cert (ea_double_superexp_translation phi) = true ->
  exists result, translate_ea_2s classic phi cert candidates = Some result.
Proof.
  intros Hphi Hcert.
  destruct (@seeded_conservation_search_total ea_double_superexp_translation full_nat_constant
    (ea_h_double_superexp_family classic) phi cert candidates Hphi Hcert) as [r Hr].
  unfold translate_ea_2s. rewrite Hr. eauto.
Qed.

Theorem translate_ea_s_source_checked classic phi cert candidates result :
  translate_ea_s classic phi cert candidates = Some result ->
  pi1_pred_sentenceb phi = true /\ check_proof TEA cert (ea_superexp_translation phi) = true.
Proof. apply seeded_conservation_search_source_checked. Qed.

Theorem translate_ea_2s_source_checked classic phi cert candidates result :
  translate_ea_2s classic phi cert candidates = Some result ->
  pi1_pred_sentenceb phi = true /\ check_proof TEA cert (ea_double_superexp_translation phi) = true.
Proof.
  unfold translate_ea_2s.
  destruct (@seeded_conservation_search ea_double_superexp_translation full_nat_constant
    (ea_h_double_superexp_family classic) phi cert candidates) as [r|] eqn:E;
    [|discriminate].
  intros _. exact (@seeded_conservation_search_source_checked ea_double_superexp_translation
    full_nat_constant (ea_h_double_superexp_family classic) phi cert candidates r E).
Qed.

Theorem translate_ea_s_sound classic phi cert candidates result :
  translate_ea_s classic phi cert candidates = Some result ->
  check_proof TH (certificate (family_checked result))
    (full_nat_translation (checked_margin result) phi) = true /\
  check_code_for TH (full_nat_translation (checked_margin result) phi) (family_code result) = true.
Proof. apply seeded_conservation_search_sound. Qed.

Theorem translate_ea_2s_sound classic phi cert candidates result :
  translate_ea_2s classic phi cert candidates = Some result ->
  checked_margin result = 0 /\
  check_proof TH (certificate (family_checked result)) (full_nat_translation 0 phi) = true /\
  check_code_for TH (full_nat_translation 0 phi) (family_code result) = true.
Proof.
  unfold translate_ea_2s.
  destruct (@seeded_conservation_search ea_double_superexp_translation full_nat_constant
    (ea_h_double_superexp_family classic) phi cert candidates) as [r|] eqn:E;
    [|discriminate].
  intro H. inversion H; subst result. split; [reflexivity|].
  split; [exact (certificate_ok (family_checked r))|apply checked_family_code_checked].
Qed.

Theorem translate_ea_s_rejects classic phi cert candidates :
  pi1_pred_sentenceb phi = false \/ check_proof TEA cert (ea_superexp_translation phi) = false ->
  translate_ea_s classic phi cert candidates = None.
Proof. apply seeded_conservation_search_rejects. Qed.

Theorem translate_ea_2s_rejects classic phi cert candidates :
  pi1_pred_sentenceb phi = false \/ check_proof TEA cert (ea_double_superexp_translation phi) = false ->
  translate_ea_2s classic phi cert candidates = None.
Proof.
  intro H. unfold translate_ea_2s.
  rewrite (@seeded_conservation_search_rejects ea_double_superexp_translation full_nat_constant
    (ea_h_double_superexp_family classic) phi cert candidates H). reflexivity.
Qed.

Theorem translate_ea_s_uses_candidate classic phi cert candidates result :
  pi1_pred_sentenceb phi = true ->
  check_proof TEA cert (ea_superexp_translation phi) = true ->
  first_checked_candidate TH (fun n => full_nat_translation n phi) candidates = Some result ->
  translate_ea_s classic phi cert candidates = Some result.
Proof. apply seeded_conservation_search_uses_candidate. Qed.

Theorem translate_ea_2s_uses_candidate classic phi cert candidates result :
  pi1_pred_sentenceb phi = true ->
  check_proof TEA cert (ea_double_superexp_translation phi) = true ->
  first_checked_candidate TH (fun n => full_nat_constant n phi) candidates = Some result ->
  translate_ea_2s classic phi cert candidates = Some (full_nat_zero_result phi result).
Proof.
  intros Hphi Hcert Hcandidate. unfold translate_ea_2s.
  rewrite (@seeded_conservation_search_uses_candidate ea_double_superexp_translation
    full_nat_constant (ea_h_double_superexp_family classic) phi cert candidates result
    Hphi Hcert Hcandidate). reflexivity.
Qed.

Print Assumptions ea_h_superexp_conservation.
Print Assumptions ea_h_double_superexp_conservation.
Print Assumptions ea_h_double_superexp_family.
Print Assumptions translate_ea_s_total.
Print Assumptions translate_ea_2s_total.
Print Assumptions translate_ea_s_source_checked.
Print Assumptions translate_ea_2s_source_checked.
Print Assumptions translate_ea_s_sound.
Print Assumptions translate_ea_2s_sound.
Print Assumptions translate_ea_s_rejects.
Print Assumptions translate_ea_2s_rejects.
Print Assumptions translate_ea_s_uses_candidate.
Print Assumptions translate_ea_2s_uses_candidate.
