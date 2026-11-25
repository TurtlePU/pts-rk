(** A derived, bounded cache for every accepted closed full-source input.
    The original producer output and original typing judgment are retained. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateSubstitution
  CertificateClassifierErasure CertificateClassifierBounds CertificateClassifierMass
  CertificateMass CertificateSpanBudget CertificateHereditaryCache CertificateCacheCorrectness
  CertificateCacheBounds CertificateCacheMass ExplicitCompressedCompiler ExplicitCompilerInitialization
  ExplicitCompilerBudget ProofBinaryCodec PositiveNormalizationSourceCoverage.

Module ExplicitCompilerCache.
Import NativeProofCodes.NativeProofCodes CertificateSubstitution.CertificateSubstitution
  CertificateClassifierErasure.CertificateClassifierErasure
  CertificateClassifierBounds.CertificateClassifierBounds CertificateClassifierMass.CertificateClassifierMass
  CertificateMass.CertificateMass CertificateSpanBudget.CertificateSpanBudget
  CertificateHereditaryCache.CertificateHereditaryCache CertificateCacheCorrectness.CertificateCacheCorrectness
  CertificateCacheBounds.CertificateCacheBounds CertificateCacheMass.CertificateCacheMass
  ExplicitCompressedCompiler.ExplicitCompressedCompiler
  ExplicitCompilerInitialization.ExplicitCompilerInitialization
  ExplicitCompilerBudget.ExplicitCompilerBudget
  PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage.

Lemma classifier_envelope_tower M D X : M+2*D+32 <= X -> envelope M D <= tower 3 X.
Proof.
  intro HX; pose proof (double_le_power X ltac:(lia)) as H2.
  assert (HB : 2*M+4 <= 2^X) by lia.
  assert (HE : 3^D <= 2^X).
  { eapply Nat.le_trans with (m := 4^D).
    - apply Nat.pow_le_mono_l; lia.
    - change ((2^2)^D <= 2^X); rewrite <- Nat.pow_mul_r.
      apply Nat.pow_le_mono_r; lia. }
  eapply Nat.le_trans with (m := (2^X)^(2^X)).
  - unfold envelope; apply Nat.pow_le_mono; lia.
  - rewrite <- Nat.pow_mul_r.
    change (2^(X*2^X) <= 2^(2^(2^X))).
    apply Nat.pow_le_mono_r; [lia |].
    eapply Nat.le_trans with (m := 2^(2*X)).
    + replace (2*X) with (X+X) by lia; rewrite Nat.pow_add_r; nia.
    + apply Nat.pow_le_mono_r; lia.
Qed.

Lemma cache_mass_tower M D X : M+2*D+32 <= X ->
  M*cache_coefficient M D <= tower 5 X.
Proof.
  intro HX.
  pose proof (classifier_envelope_tower M D X HX) as HE.
  assert (HP : 10*(M+1)^2 <= tower 3 X).
  { eapply Nat.le_trans with (m := 100*(X+2)^4).
    - assert (H1 : (M+1)^2 <= (X+2)^2) by (apply Nat.pow_le_mono_l; lia).
      assert (H2 : (X+2)^2 <= (X+2)^4) by (apply Nat.pow_le_mono_r; lia).
      lia.
    - pose proof (polynomial_budget 0 X) as HB; rewrite Nat.add_0_r in HB.
      eapply Nat.le_trans; [exact HB |].
      apply step_budget_tower; lia. }
  set (Z := tower 3 X) in *.
  assert (HZX : X <= Z) by
    (unfold Z; change (tower 0 X <= tower 3 X); apply tower_height_monotone; lia).
  assert (HZ : 2 <= Z) by lia.
  pose proof (double_le_power Z HZ) as H2.
  assert (HB : M*cache_coefficient M D <= 2*Z*Z).
  { unfold cache_coefficient; eapply Nat.le_trans with (m := Z*(2*Z));
      [apply Nat.mul_le_mono; lia | nia]. }
  eapply Nat.le_trans; [exact HB |].
  eapply Nat.le_trans with (m := (2^Z)^2).
  - pose proof (Nat.mul_le_mono _ _ _ _ H2 H2); cbn [Nat.pow] in *; nia.
  - rewrite <- Nat.pow_mul_r.
    replace 5 with (2+3) by lia; rewrite tower_composition; fold Z.
    change (2^(Z*2) <= 2^(2^Z)); apply Nat.pow_le_mono_r; lia.
Qed.

Definition empty_environment : Fin 0 -> result 0 := fun i => match i with end.
Definition cached_translation c HC t A E :=
  decorate (translation c HC 0 ε t A E) ε empty_environment.

Theorem translation_cached c HC t A E : cached (cached_translation c HC t A E).
Proof. apply decorated. Qed.
Theorem cached_translation_checked c HC t A E :
  checked ε (cached_translation c HC t A E)
    (subject (translation c HC 0 ε t A E)) (type (translation c HC 0 ε t A E)).
Proof.
  apply decorated_checked.
  - split; [exact (proj1 (translation_checked c HC 0 ε t A E)) | split; reflexivity].
  - intro i; inversion i.
Qed.
Theorem cached_translation_output c HC t A E :
  produce ε (cached_translation c HC t A E) = produce ε (translation c HC 0 ε t A E).
Proof. apply producer_output. Qed.

Theorem binary_cache_support p c HC t A E : ProofBinaryCodec.decode p = Some c ->
  let L := ProofBinaryCodec.bitlength p in
  supported (cached_translation c HC t A E) (2*L*L*(3*L+1)).
Proof.
  intros HD L; destruct (binary_translation p c HC 0 ε t A E HD) as [HP HH]; fold L in HP,HH.
  eapply supported_mono.
  - apply decorated_supported with (R := 2*L*L) (Q := 2*L*L).
    + exact HP.
    + intro i; inversion i.
    + lia.
  - pose proof (Nat.mul_le_mono_l _ _ (2*L*L) HH); nia.
Qed.

Theorem binary_cache_height p c HC t A E : ProofBinaryCodec.decode p = Some c ->
  let L := ProofBinaryCodec.bitlength p in
  height (cached_translation c HC t A E) <= 9*L*L+9*L+1.
Proof.
  intros HD L; destruct (binary_translation p c HC 0 ε t A E HD) as [_ HH]; fold L in HH.
  eapply Nat.le_trans.
  - apply decorated_height with (E := 3*L); [exact HH | intro i; inversion i].
  - unfold cache_height; pose proof (Nat.mul_le_mono _ _ _ _ HH HH); nia.
Qed.

Theorem binary_cache_mass p c HC t A E : ProofBinaryCodec.decode p = Some c ->
  let L := ProofBinaryCodec.bitlength p in
  certificate_mass (cached_translation c HC t A E) <= tower (3*L+5) (7*L+64).
Proof.
  intros HD L; set (M := tower (3*L) (L+32)).
  pose proof (binary_structural_bound c HC 0 ε t A E p HD) as HM; fold L M in HM.
  destruct (binary_translation p c HC 0 ε t A E HD) as [_ HH]; fold L in HH.
  eapply Nat.le_trans.
  - apply decorated_mass with (M := M) (D := 3*L).
    + cbn [context_mass]; lia.
    + intro i; inversion i.
    + exact HH.
  - eapply Nat.le_trans with (m := M*cache_coefficient M (3*L)).
    + apply Nat.mul_le_mono_r; exact HM.
    + eapply Nat.le_trans; [apply cache_mass_tower with (X := M+6*L+32); lia |].
      replace (3*L+5) with (5+3*L) by lia; rewrite tower_composition; apply tower_monotone.
      unfold M; replace (7*L+64) with ((L+32)+(6*L+32)) by lia.
      replace (tower (3*L) (L+32)+6*L+32) with (tower (3*L) (L+32)+(6*L+32)) by lia.
      apply tower_additive.
Qed.

End ExplicitCompilerCache.
Print Assumptions ExplicitCompilerCache.translation_cached.
Print Assumptions ExplicitCompilerCache.cached_translation_checked.
Print Assumptions ExplicitCompilerCache.cached_translation_output.
Print Assumptions ExplicitCompilerCache.binary_cache_support.
Print Assumptions ExplicitCompilerCache.binary_cache_height.
Print Assumptions ExplicitCompilerCache.binary_cache_mass.
