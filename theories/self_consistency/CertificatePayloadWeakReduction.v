(** The finite classifier-payload cache survives every actual weak step,
    including arbitrary function-position depth. The bounds remain explicit. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets CertificateMass
  CertificatePacketMass CertificateClassifierErasure CertificateClassifierBounds CertificateSpanBudget
  CertificateParallelErasureBounds CertificateSpanPackets CertificateBetaMass CertificateHereditaryCache
  CertificateCacheCorrectness CertificatePayloadViews CertificatePayloadBeta CertificatePayloadCache CertificateCachedWeakReduction PositiveNormalizationCertificates.

Module CertificatePayloadWeakReduction.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets CertificateMass.CertificateMass
  CertificatePacketMass.CertificatePacketMass CertificateClassifierErasure.CertificateClassifierErasure
  CertificateClassifierBounds.CertificateClassifierBounds CertificateSpanBudget.CertificateSpanBudget
  CertificateParallelErasureBounds.CertificateParallelErasureBounds CertificateSpanPackets.CertificateSpanPackets
  CertificateBetaMass.CertificateBetaMass CertificateHereditaryCache.CertificateHereditaryCache
  CertificateCacheCorrectness.CertificateCacheCorrectness CertificatePayloadViews.CertificatePayloadViews
  CertificatePayloadBeta.CertificatePayloadBeta CertificatePayloadCache.CertificatePayloadCache
  CertificateCachedWeakReduction.CertificateCachedWeakReduction PositiveNormalizationCertificates.PositiveNormalizationCertificates.

Theorem weak_ready w : forall n (t v : Term nat n),
  witness_target t w = Some v -> forall G T (P : CertificateFor G t T) H R M,
  valid_environment G H -> ready (raw P) -> budget P R ->
  certificate_mass (raw P) <= M -> context_mass G <= M ->
  exists P' : CertificateFor G v T,
    ready (raw P') /\ budget P' (3*R) /\
    height (raw P') <= 3*height (raw P)+3 /\
    certificate_mass (raw P') <= certificate_mass (raw P)*beta_mass_bound R M.
Proof.
  induction w as [da dx|w IH]; intros n t v ET G T P H R M HH HP HR HM HG.
  - destruct t; try discriminate; destruct t1; try discriminate.
    inversion ET; subst v.
    destruct (beta_ready _ _ _ _ _ _ P H R M HH HP HR HM HG)
      as [P' [HC [HS [HD HB]]]].
    exists P'; split; [exact HC | split; [exact HS | split; [exact HD |]]].
    pose proof (certificate_mass_positive _ (raw P)); nia.
  - destruct t; try discriminate; cbn [witness_target] in ET.
    destruct (witness_target t1 w) as [f'|] eqn:EF; try discriminate; inversion ET; subst v.
    destruct (application_ready_view _ _ _ _ _ P R (cached_core _ _ (proj1 HP)) (proj2 HP) HR)
      as [A [B [PF [PU [j [HJ [HF [HU [HBT [HDF [HDU [HMP [CF CU]]]]]]]]]]]]].
    assert (MF : certificate_mass (raw PF) <= M) by lia.
    assert (MU : certificate_mass (raw PU) <= M) by lia.
    destruct (IH _ _ _ EF _ _ PF H (R-j) M HH CF HF MF HG)
      as [PF' [CF' [HF' [HDF' MF']]]].
    destruct (available_cached_classifier _ _ _ _ P H R HH HP HR)
      as [r [PC [CC [HC [HDC [MC EC]]]]]].
    pose proof (certificate_mass_positive _ (raw P)) as MPpos.
    pose proof (certificate_mass_positive _ (raw PU)) as MUpos.
    assert (HMpos : 1 <= M) by lia.
    destruct (typed_fields _ _ _ _ PF M MF) as [Hf HProd].
    destruct (typed_fields _ _ _ _ PU M MU) as [Hu _].
    destruct (typed_fields _ _ _ _ P M HM) as [_ HT].
    cbn [nodes] in HProd.
    assert (Hf' : nodes f' <= M^2).
    { eapply Nat.le_trans; [eapply weak_target_nodes; exact EF |].
      apply Nat.pow_le_mono_l; exact Hf. }
    assert (H23 : M^2 <= M^3) by (apply Nat.pow_le_mono_r; lia).
    assert (HBsub : nodes (B ◁ t2) <= M^3).
    { eapply Nat.le_trans; [apply nodes_subst |].
      eapply Nat.le_trans with (m := M^2*M).
      - apply Nat.mul_le_mono; lia.
      - cbn [Nat.pow]; nia. }
    destruct (bounded_span _ _ _ _ R (M^3) HBT HJ HBsub ltac:(lia)) as [e [HE ME]].
    exists (conversion_certificate (application_certificate PF' PU) PC e HE); split.
    + destruct CF' as [CF' CPF'], CU as [CU CPU]; split.
      * change (cached (raw PF') /\ cached (raw PU)); split; assumption.
      * change ((payloads (raw PF') /\ payloads (raw PU)) /\ cached (raw PC)); tauto.
    + split.
      * eapply budget_mono.
        -- apply conversion_budget; [apply application_budget; [exact HF' | exact HU] | exact HC | exact HBT].
        -- lia.
      * split.
        -- cbn [conversion_certificate application_certificate raw height]; lia.
        -- assert (MF'' : certificate_mass (raw PF') <= certificate_mass (raw PF)*beta_mass_bound R M).
           { eapply Nat.le_trans; [exact MF' |].
             apply Nat.mul_le_mono_l, beta_mass_monotone; lia. }
           assert (HOver : 3+2*nodes f'+2*nodes t2+nodes A+nodes B+nodes (B ◁ t2)+nodes T+
             certificate_mass (raw PU)+certificate_mass (raw PC)+equality_mass e <= beta_mass_bound R M).
           { unfold beta_mass_bound.
             eapply Nat.le_trans with (m := span_mass_bound R (M^3)+20*(M+1)^3).
             - cbn [Nat.pow] in *; nia.
             - nia. }
           cbn [conversion_certificate application_certificate raw certificate_mass nodes].
           assert (HMParent : certificate_mass (raw PF)+1 <= certificate_mass (raw P)) by lia.
           pose proof (Nat.mul_le_mono_r _ _ (beta_mass_bound R M) HMParent); nia.
Qed.

End CertificatePayloadWeakReduction.
Print Assumptions CertificatePayloadWeakReduction.weak_ready.
