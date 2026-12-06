(** Checked candidate certificates accelerate the reference enumerator.
    Candidates can only shorten a successful search: the unchanged checker
    verifies each candidate, and the proved conservation theorem supplies
    termination of the fallback. Invalid source proofs are rejected first. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories ProofCode CertifiedProofSearch.
Import ListNotations.
Set Implicit Arguments.

Definition checked_candidate T target (n : nat) (cert : proof_data axiom_tag) :
    option (CheckedFamily T target).
Proof.
  destruct (Bool.bool_dec (check_proof T cert (target n)) true) as [H|H];
    [|exact None].
  apply Some. refine {| checked_margin := n;
    family_checked := {| certificate := cert; certificate_ok := H |};
    family_code := encode_packet_code (Packet T (target n) cert) |}.
  reflexivity.
Defined.

Theorem checked_candidate_total T target n cert :
  check_proof T cert (target n) = true ->
  exists output, checked_candidate T target n cert = Some output.
Proof.
  intro H. unfold checked_candidate.
  destruct (Bool.bool_dec (check_proof T cert (target n)) true); [eauto|contradiction].
Qed.

Theorem checked_candidate_exact T target n cert output :
  checked_candidate T target n cert = Some output ->
  checked_margin output = n /\ certificate (family_checked output) = cert /\
  check_proof T cert (target n) = true.
Proof.
  unfold checked_candidate.
  destruct (Bool.bool_dec (check_proof T cert (target n)) true); [|discriminate].
  intro H. inversion H. auto.
Qed.

Fixpoint first_checked_candidate T target (candidates : list (nat * proof_data axiom_tag)) :
    option (CheckedFamily T target) :=
  match candidates with
  | [] => None
  | (n, cert) :: rest =>
      match checked_candidate T target n cert with
      | Some result => Some result
      | None => first_checked_candidate T target rest
      end
  end.

Theorem first_checked_candidate_member T target candidates output :
  first_checked_candidate T target candidates = Some output ->
  In (checked_margin output, certificate (family_checked output)) candidates.
Proof.
  induction candidates as [|[n cert] rest IH]; cbn; [discriminate|].
  destruct (checked_candidate T target n cert) as [candidate|] eqn:E.
  - intro H. inversion H; subst. apply checked_candidate_exact in E as [En [Ec _]].
    left. apply f_equal2; symmetry; assumption.
  - intro H. right. now apply IH.
Qed.

Theorem first_checked_candidate_available T target candidates n cert :
  In (n,cert) candidates -> check_proof T cert (target n) = true ->
  exists output, first_checked_candidate T target candidates = Some output.
Proof.
  induction candidates as [|[m other] rest IH]; cbn; [contradiction|].
  intros [E|Hin] Hcheck.
  - inversion E; subst m other. destruct (checked_candidate_total T target n cert Hcheck) as [out Hout].
    rewrite Hout. eauto.
  - destruct (checked_candidate T target m other); [eauto|]. now apply IH.
Qed.

Definition seeded_conservation_search source target
    (conservation : margin_conservation source target) phi
    (source_certificate : proof_data axiom_tag)
    (candidates : list (nat * proof_data axiom_tag)) :
    option (CheckedFamily TH (fun n => target n phi)).
Proof.
  destruct (Bool.bool_dec (pi1_pred_sentenceb phi) true) as [Hphi|Hphi];
    [|exact None].
  destruct (Bool.bool_dec (check_proof TEA source_certificate (source phi)) true)
    as [Hcert|Hcert]; [|exact None].
  destruct (first_checked_candidate TH (fun n => target n phi) candidates) as [output|];
    [exact (Some output)|].
  apply Some, h_margin_proof_search. apply conservation; [exact Hphi|].
  now apply object_checker_sound in Hcert.
Defined.

Theorem seeded_conservation_search_total source target
    (conservation : margin_conservation source target) phi source_certificate candidates :
  pi1_pred_sentenceb phi = true -> check_proof TEA source_certificate (source phi) = true ->
  exists output, seeded_conservation_search conservation phi source_certificate candidates = Some output.
Proof.
  intros Hphi Hcert. unfold seeded_conservation_search.
  destruct (Bool.bool_dec (pi1_pred_sentenceb phi) true); [|contradiction].
  destruct (Bool.bool_dec (check_proof TEA source_certificate (source phi)) true); [|contradiction].
  destruct (first_checked_candidate TH (fun n => target n phi) candidates); eauto.
Qed.

Theorem seeded_conservation_search_uses_candidate source target
    (conservation : margin_conservation source target) phi source_certificate candidates output :
  pi1_pred_sentenceb phi = true -> check_proof TEA source_certificate (source phi) = true ->
  first_checked_candidate TH (fun n => target n phi) candidates = Some output ->
  seeded_conservation_search conservation phi source_certificate candidates = Some output.
Proof.
  intros Hphi Hcert Hcandidate. unfold seeded_conservation_search.
  destruct (Bool.bool_dec (pi1_pred_sentenceb phi) true); [|contradiction].
  destruct (Bool.bool_dec (check_proof TEA source_certificate (source phi)) true); [|contradiction].
  now rewrite Hcandidate.
Qed.

Theorem seeded_conservation_search_sound source target
    (conservation : margin_conservation source target) phi source_certificate candidates output :
  seeded_conservation_search conservation phi source_certificate candidates = Some output ->
  check_proof TH (certificate (family_checked output)) (target (checked_margin output) phi) = true /\
  check_code_for TH (target (checked_margin output) phi) (family_code output) = true.
Proof.
  intros _. split; [exact (certificate_ok (family_checked output))|apply checked_family_code_checked].
Qed.

Theorem seeded_conservation_search_source_checked source target
    (conservation : margin_conservation source target) phi source_certificate candidates output :
  seeded_conservation_search conservation phi source_certificate candidates = Some output ->
  pi1_pred_sentenceb phi = true /\ check_proof TEA source_certificate (source phi) = true.
Proof.
  unfold seeded_conservation_search.
  destruct (Bool.bool_dec (pi1_pred_sentenceb phi) true); [|discriminate].
  destruct (Bool.bool_dec (check_proof TEA source_certificate (source phi)) true); [auto|discriminate].
Qed.

Theorem seeded_conservation_search_rejects source target
    (conservation : margin_conservation source target) phi source_certificate candidates :
  pi1_pred_sentenceb phi = false \/ check_proof TEA source_certificate (source phi) = false ->
  seeded_conservation_search conservation phi source_certificate candidates = None.
Proof.
  unfold seeded_conservation_search.
  destruct (Bool.bool_dec (pi1_pred_sentenceb phi) true);
    destruct (Bool.bool_dec (check_proof TEA source_certificate (source phi)) true);
    intro H; try reflexivity; destruct H; congruence.
Qed.

Print Assumptions checked_candidate_exact.
Print Assumptions first_checked_candidate_member.
Print Assumptions first_checked_candidate_available.
Print Assumptions seeded_conservation_search_total.
Print Assumptions seeded_conservation_search_uses_candidate.
Print Assumptions seeded_conservation_search_sound.
Print Assumptions seeded_conservation_search_source_checked.
Print Assumptions seeded_conservation_search_rejects.
