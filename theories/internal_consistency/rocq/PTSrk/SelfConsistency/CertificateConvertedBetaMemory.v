(** The actual beta_packet's argument conversion is supplied by declaration
    payloads already retained in its body. Both conversion certificates and
    the final type classifier remain the ORIGINAL checked packet operations. *)
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets
  CertificateBetaTransport CertificateTypingMemory CertificateMemorySubstitution
  CertificateBetaMemory MemoryPruning MemoryContextCompletion MemoryContextSubstitution
  PositiveNormalizationMemory PositiveNormalizationMemoryReduction.

Module CertificateConvertedBetaMemory.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateBetaTransport.CertificateBetaTransport
  CertificateTypingMemory.CertificateTypingMemory
  CertificateMemorySubstitution.CertificateMemorySubstitution
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  MemoryPruning.MemoryPruning MemoryContextCompletion.MemoryContextCompletion.

Definition retained {n} (p : Certificate n) H := complete (certificate_memory p) H.

Theorem converted_substitution n G Ann a body C u A
  (PA : @CertificateFor n G Ann (𝓤 a)) (PB : CertificateFor (G & Ann) body C)
  (PU : CertificateFor G u A) d HD H :
  pruning (retained (raw (substitution_certificate PB (conversion_certificate PU PA d HD))) H)
    (memory_subst (retained (raw PB) (extend H (retained (raw PA) H))) (retained (raw PU) H)).
Proof.
  unfold retained.
  eapply transitive.
  - apply MemoryContextSubstitution.MemoryContextSubstitution.completed;
      [apply CertificateBetaMemory.CertificateBetaMemory.substituted_core|intro i;apply reflexive].
  - unfold memory_subst;apply MemoryContextSubstitution.MemoryContextSubstitution.replaced.
    intro i;dependent elimination i as [fzero|fsucc i].
    + change (pruning
        (Keep (complete (certificate_memory (raw PU)) H) (complete (certificate_memory (raw PA)) H))
        (Keep (complete (certificate_memory (raw PU)) H)
          (memory_subst (memory_shift (complete (certificate_memory (raw PA)) H))
            (complete (certificate_memory (raw PU)) H)))).
      rewrite substituted_shift;apply reflexive.
    + change (pruning (Keep (MVar i) (H i))
        (Keep (MVar i) (memory_subst (memory_shift (H i))
          (complete (certificate_memory (raw PU)) H)))).
      rewrite substituted_shift;apply reflexive.
Qed.

Definition input_memory {n G Ann a body C u A T r}
  (PA : @CertificateFor n G Ann (𝓤 a)) (PB : CertificateFor (G & Ann) body C)
  (PU : CertificateFor G u A) (PC : CertificateFor G T (𝓤 r)) H :=
  Keep (Keep
    (MApp (MLam (retained (raw PA) H) (retained (raw PB) (extend H (retained (raw PA) H))))
      (retained (raw PU) H)) (retained (raw PC) H)) (complete (embed T) H).

Definition output_memory {n G Ann a body C u A T r}
  (PA : @CertificateFor n G Ann (𝓤 a)) (PB : CertificateFor (G & Ann) body C)
  (PU : CertificateFor G u A) (PC : CertificateFor G T (𝓤 r)) H :=
  Keep (Keep
    (memory_apply (MLam (retained (raw PA) H) (retained (raw PB) (extend H (retained (raw PA) H))))
      (retained (raw PU) H)) (retained (raw PC) H)) (complete (embed T) H).

Theorem beta_reduces n G Ann a body C u A T r
  (PA : @CertificateFor n G Ann (𝓤 a)) (PB : CertificateFor (G & Ann) body C)
  (PU : CertificateFor G u A) (PC : CertificateFor G T (𝓤 r)) H :
  memory_reduces n (input_memory PA PB PU PC H) (output_memory PA PB PU PC H).
Proof. apply reduces_keep;[apply reduces_keep;[apply apply_reduces|constructor]|constructor]. Qed.

Theorem beta_tracked n G Ann a body C u A T r
  (PA : @CertificateFor n G Ann (𝓤 a)) (PB : CertificateFor (G & Ann) body C)
  (PU : CertificateFor G u A) (PC : CertificateFor G T (𝓤 r)) d HD e HE H :
  pruning (retained (raw (beta_packet PA PB PU PC d HD e HE)) H)
    (output_memory PA PB PU PC H).
Proof.
  change (pruning
    (Keep (Keep (retained (raw (substitution_certificate PB (conversion_certificate PU PA d HD))) H)
      (retained (raw PC) H)) (complete (embed T) H))
    (output_memory PA PB PU PC H)).
  unfold output_memory;apply prune_keep;[apply prune_keep|apply reflexive];
    [|apply reflexive].
  cbn [memory_apply];repeat apply prune_drop;apply converted_substitution.
Qed.

End CertificateConvertedBetaMemory.
Print Assumptions CertificateConvertedBetaMemory.converted_substitution.
Print Assumptions CertificateConvertedBetaMemory.beta_reduces.
Print Assumptions CertificateConvertedBetaMemory.beta_tracked.
