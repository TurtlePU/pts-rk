(** Replay the actual zero-margin consequence of the guarded checker theorem.
    The finite separation list is computed from its certified Hilbert lines. *)
From Stdlib Require Import Lists.List.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories ProofCode CertifiedProofSearch FullNATInterpretation.
From PTSHw Require HWFormulaC.
From HRealization Require HInterpretCertificate.
From ProofSpecific Require Direct Target.
From RankFragment Require Publication Replay.
Import FirstOrder FunctionalSyntax ListNotations.

Theorem packet cert p (ok : Theories.check_proof Theories.TH cert p = true) :
  @derives 0 [] (Publication.translated (Replay.inventory cert) p).
Proof.
  exact (Publication.combine _ cert p (HInterpretCertificate.include_proof _ _ ok)
    (Replay.checked _ _ ok)).
Qed.

(** Any finite collection of accepted proofs can share the same interpretation. *)
Definition common_inventory (proofs : list (Hilbert.proof_data Theories.axiom_tag)) :=
  flat_map Replay.inventory proofs.

Theorem common_packet proofs cert p (listed : In cert proofs)
  (ok : Theories.check_proof Theories.TH cert p = true) :
  @derives 0 [] (Publication.translated (common_inventory proofs) p).
Proof.
  apply (Publication.combine _ cert p (HInterpretCertificate.include_proof _ _ ok)).
  assert (covered : incl (Replay.inventory cert) (common_inventory proofs)).
  { intros q used. apply in_flat_map. exists cert. auto. }
  pose proof (Replay.prefix _ cert [] (Forall_nil _) covered (Hilbert.check_valid _ _ _ ok)) as replay.
  eapply Hilbert.forall_nth_error; [exact replay|exact (Hilbert.check_last _ _ _ ok)].
Qed.

Definition source (classic : forall P : Prop, ~~ P -> P) :=
  CertifiedProofSearch.certified_single_proof (Direct.deduction classic).

Definition sentence classic :=
  Publication.translated (Replay.inventory (Hilbert.certificate (source classic)))
    (FullNATInterpretation.full_nat_translation 0 HWFormulaC.encoded_C).

Theorem exact_target classic : @derives 0 [] (sentence classic).
Proof. exact (@packet _ _ (Hilbert.certificate_ok (source classic))). Qed.

Theorem checked_target (classic : forall P : Prop, ~~ P -> P) :
  exists cert, Theories.check_proof Theories.TH cert Target.target = true /\
    @derives 0 [] (Publication.translated (Replay.inventory cert) Target.target).
Proof.
  exists (Hilbert.certificate (source classic)).
  split; [exact (Hilbert.certificate_ok (source classic)) | exact (exact_target classic)].
Qed.
Print Assumptions packet.
Print Assumptions exact_target.
Print Assumptions checked_target.

Theorem encoded classic :
  let proof := Hilbert.certificate (source classic) in
  ProofCode.check_code_for Theories.TH Target.target
    (ProofCode.encode_packet_code (ProofCode.Packet Theories.TH Target.target proof)) = true.
Proof. cbn zeta. rewrite ProofCode.check_code_encode.
  exact (Hilbert.certificate_ok (source classic)).
Qed.
Print Assumptions common_packet.
Print Assumptions encoded.
