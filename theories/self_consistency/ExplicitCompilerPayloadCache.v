(** The finite classifier-payload cache is derived from every accepted
    closed original binary source, with bounds in its original length. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateSubstitution
  CertificateClassifierBounds CertificateClassifierMass CertificateMass CertificateSpanBudget CertificateHereditaryCache
  CertificateCacheCorrectness CertificateCacheMass CertificatePayloadCache
  CertificatePayloadCacheBounds ExplicitCompressedCompiler ExplicitCompilerCache
  ProofBinaryCodec PositiveNormalizationSourceCoverage.

Module ExplicitCompilerPayloadCache.
Import NativeProofCodes.NativeProofCodes CertificateSubstitution.CertificateSubstitution
  CertificateClassifierBounds.CertificateClassifierBounds CertificateClassifierMass.CertificateClassifierMass
  CertificateMass.CertificateMass
  CertificateSpanBudget.CertificateSpanBudget CertificateHereditaryCache.CertificateHereditaryCache
  CertificateCacheCorrectness.CertificateCacheCorrectness CertificateCacheMass.CertificateCacheMass
  CertificatePayloadCache.CertificatePayloadCache CertificatePayloadCacheBounds.CertificatePayloadCacheBounds
  ExplicitCompressedCompiler.ExplicitCompressedCompiler ExplicitCompilerCache.ExplicitCompilerCache
  PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage.

Definition ready_translation c HC t A E :=
  decorate_payloads (cached_translation c HC t A E) ε empty_environment.

Theorem translation_ready c HC t A E : ready (ready_translation c HC t A E).
Proof. apply initialized_ready. Qed.

Theorem ready_translation_checked c HC t A E :
  checked ε (ready_translation c HC t A E)
    (subject (translation c HC 0 ε t A E)) (type (translation c HC 0 ε t A E)).
Proof.
  apply initialized_checked.
  - split; [exact (proj1 (translation_checked c HC 0 ε t A E)) | split; reflexivity].
  - intro i; inversion i.
Qed.

Theorem ready_translation_output c HC t A E :
  produce ε (ready_translation c HC t A E) = produce ε (translation c HC 0 ε t A E).
Proof. apply initialized_producer_output. Qed.

Theorem binary_ready_support p c HC t A E : ProofBinaryCodec.decode p = Some c ->
  let L := ProofBinaryCodec.bitlength p in
  let R := 2*L*L*(3*L+1) in let D := 9*L*L+9*L+1 in
  supported (ready_translation c HC t A E) (R*(D+1)).
Proof.
  intros HD L R D.
  pose proof (binary_cache_support p c HC t A E HD) as HP; fold L R in HP.
  pose proof (binary_cache_height p c HC t A E HD) as HH; fold L D in HH.
  eapply supported_mono.
  - apply payload_support with (R := R) (Q := R).
    + exact HP.
    + intro i; inversion i.
    + lia.
  - pose proof (Nat.mul_le_mono_l _ _ R HH); nia.
Qed.

Theorem binary_ready_height p c HC t A E : ProofBinaryCodec.decode p = Some c ->
  let L := ProofBinaryCodec.bitlength p in let D := 9*L*L+9*L+1 in
  height (ready_translation c HC t A E) <= D*D+4*D+1.
Proof.
  intros HD L D.
  pose proof (binary_cache_height p c HC t A E HD) as HH; fold L D in HH.
  eapply Nat.le_trans.
  - apply payload_height with (E := D); [exact HH | intro i; inversion i].
  - unfold payload_height_bound; pose proof (Nat.mul_le_mono _ _ _ _ HH HH); nia.
Qed.

Theorem binary_ready_mass p c HC t A E : ProofBinaryCodec.decode p = Some c ->
  let L := ProofBinaryCodec.bitlength p in
  certificate_mass (ready_translation c HC t A E) <=
    tower (3*L+10) (18*L*L+25*L+98).
Proof.
  intros HD L; set (M := tower (3*L+5) (7*L+64)); set (D := 9*L*L+9*L+1).
  pose proof (binary_cache_mass p c HC t A E HD) as HM; fold L M in HM.
  pose proof (binary_cache_height p c HC t A E HD) as HH; fold L D in HH.
  eapply Nat.le_trans.
  - apply payload_mass with (M := M) (D := D).
    + cbn [context_mass]; rewrite Nat.add_0_r; exact HM.
    + intro i; inversion i.
    + exact HH.
  - eapply Nat.le_trans with (m := M*cache_coefficient M D).
    + apply Nat.mul_le_mono_r; exact HM.
    + eapply Nat.le_trans; [apply cache_mass_tower with (X := M+2*D+32); lia |].
      replace (3*L+10) with (5+(3*L+5)) by lia;
        rewrite tower_composition; apply tower_monotone.
      unfold M,D; replace (18*L*L+25*L+98) with
        ((7*L+64)+(2*(9*L*L+9*L+1)+32)) by lia.
      replace (tower (3*L+5) (7*L+64)+2*(9*L*L+9*L+1)+32) with
        (tower (3*L+5) (7*L+64)+(2*(9*L*L+9*L+1)+32)) by lia.
      apply tower_additive.
Qed.

End ExplicitCompilerPayloadCache.
Print Assumptions ExplicitCompilerPayloadCache.translation_ready.
Print Assumptions ExplicitCompilerPayloadCache.ready_translation_checked.
Print Assumptions ExplicitCompilerPayloadCache.ready_translation_output.
Print Assumptions ExplicitCompilerPayloadCache.binary_ready_support.
Print Assumptions ExplicitCompilerPayloadCache.binary_ready_height.
Print Assumptions ExplicitCompilerPayloadCache.binary_ready_mass.
