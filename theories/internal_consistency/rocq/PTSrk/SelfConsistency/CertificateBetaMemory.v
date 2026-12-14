(** Literal dependent beta is tracked by the existing non-erasing memory
    calculus. The output is the ORIGINAL substitution_certificate. General
    beta transport with annotation conversion has additional payloads. *)
From Stdlib Require Import Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets
  CertificateSubstitution CertificateTypingMemory CertificateMemorySubstitution
  MemoryPruning PositiveNormalizationMemory PositiveNormalizationMemorySubstitution
  PositiveNormalizationMemoryReduction.

Module CertificateBetaMemory.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateSubstitution.CertificateSubstitution
  CertificateTypingMemory.CertificateTypingMemory
  CertificateMemorySubstitution.CertificateMemorySubstitution
  MemoryPruning.MemoryPruning
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemorySubstitution.PositiveNormalizationMemorySubstitution
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction.

Theorem substituted_core n G A t T u
  (P : @CertificateFor (S n) (G & A) t T) (Q : CertificateFor G u A) :
  pruning (certificate_memory (raw (substitution_certificate P Q)))
    (memory_subst (certificate_memory (raw P)) (certificate_core (raw Q))).
Proof.
  pose (s:=@fin_match (Term nat n) n u (fun i=>var i)).
  pose (qs:=@fin_match (Certificate n) n (raw Q)
    (fun i=>raw (variable_certificate G i))).
  assert (HS : certificate_substitution (G & A) G s qs).
  { intro i;dependent elimination i as [fzero|fsucc i].
    - change (checked G (raw Q) u (replace s (shift A))).
      unfold shift;rewrite replace_rename;change (checked G (raw Q) u (replace (fun i=>var i) A)).
      rewrite replace_var;exact (raw_checked Q).
    - change (checked G (raw (variable_certificate G i)) (var i) (replace s (shift (G !! i)))).
      unfold shift;rewrite replace_rename.
      change (checked G (raw (variable_certificate G i)) (var i) (replace (fun i=>var i) (G !! i))).
      rewrite replace_var;exact (raw_checked (variable_certificate G i)). }
  pose proof (CertificateMemorySubstitution.CertificateMemorySubstitution.replaced
    _ (raw P) _ _ _ _ _ (proj1 (raw_checked P)) HS) as H.
  change (pruning (certificate_memory (replace_certificate (raw P) s qs))
    (memory_replace (fin_match (certificate_core (raw Q)) (fun i=>MVar i)) (certificate_memory (raw P)))).
  rewrite <- (memory_replace_ext (fun i=>certificate_core (qs i))
    (fin_match (certificate_core (raw Q)) (fun i=>MVar i))
    ltac:(intro i;dependent elimination i;reflexivity)).
  exact H.
Qed.

Theorem substituted n G A t T u
  (P : @CertificateFor (S n) (G & A) t T) (Q : CertificateFor G u A) :
  pruning (certificate_memory (raw (substitution_certificate P Q)))
    (memory_subst (certificate_memory (raw P)) (certificate_memory (raw Q))).
Proof.
  eapply transitive;[apply substituted_core|].
  apply MemoryPruning.MemoryPruning.substituted;[apply reflexive|].
  rewrite (memory_equation _ (raw Q));apply prune_drop,reflexive.
Qed.

Definition beta_memory {n G A a t T u}
  (PA : @CertificateFor n G A (𝓤 a))
  (P : CertificateFor (G & A) t T) (Q : CertificateFor G u A) :=
  Keep (memory_apply (certificate_memory (raw (lambda_certificate PA P)))
    (certificate_memory (raw Q))) (embed (T ◁ u)).

Theorem beta_reduces n G A a t T u
  (PA : @CertificateFor n G A (𝓤 a))
  (P : CertificateFor (G & A) t T) (Q : CertificateFor G u A) :
  memory_reduces n
    (certificate_memory (raw (application_certificate (lambda_certificate PA P) Q)))
    (beta_memory PA P Q).
Proof.
  change (memory_reduces n
    (Keep (MApp (certificate_memory (raw (lambda_certificate PA P)))
      (certificate_memory (raw Q))) (embed (T ◁ u)))
    (Keep (memory_apply (certificate_memory (raw (lambda_certificate PA P)))
      (certificate_memory (raw Q))) (embed (T ◁ u)))).
  apply reduces_keep;[apply apply_reduces|constructor].
Qed.

Theorem beta_tracked n G A a t T u
  (PA : @CertificateFor n G A (𝓤 a))
  (P : CertificateFor (G & A) t T) (Q : CertificateFor G u A) :
  pruning (certificate_memory (raw (substitution_certificate P Q))) (beta_memory PA P Q).
Proof.
  unfold beta_memory;cbn [lambda_certificate raw certificate_memory attach_type memory_apply].
  repeat apply prune_drop;apply substituted.
Qed.

End CertificateBetaMemory.
Print Assumptions CertificateBetaMemory.substituted_core.
Print Assumptions CertificateBetaMemory.substituted.
Print Assumptions CertificateBetaMemory.beta_reduces.
Print Assumptions CertificateBetaMemory.beta_tracked.
