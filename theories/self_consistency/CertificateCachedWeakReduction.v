(** One actual producer weak step, including arbitrary function-position
    depth. Cached premises and bounded witnesses are returned together. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets CertificateMass
  CertificatePacketMass CertificateClassifierErasure CertificateClassifierBounds CertificateSpanBudget
  CertificateParallelErasureBounds CertificateSpanPackets CertificateBetaMass CertificateHereditaryCache
  CertificateCacheCorrectness CertificateCacheViews CertificateCachedBeta PositiveNormalizationCertificates.

Module CertificateCachedWeakReduction.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets CertificateMass.CertificateMass
  CertificatePacketMass.CertificatePacketMass CertificateClassifierErasure.CertificateClassifierErasure
  CertificateClassifierBounds.CertificateClassifierBounds CertificateSpanBudget.CertificateSpanBudget
  CertificateParallelErasureBounds.CertificateParallelErasureBounds CertificateSpanPackets.CertificateSpanPackets
  CertificateBetaMass.CertificateBetaMass CertificateHereditaryCache.CertificateHereditaryCache
  CertificateCacheCorrectness.CertificateCacheCorrectness CertificateCacheViews.CertificateCacheViews
  CertificateCachedBeta.CertificateCachedBeta PositiveNormalizationCertificates.PositiveNormalizationCertificates.

Lemma span_mass_monotone R S N : R <= S -> span_mass_bound R N <= span_mass_bound S N.
Proof.
  intro H; unfold span_mass_bound; apply Nat.add_le_mono_l, Nat.mul_le_mono.
  - lia.
  - apply Nat.add_le_mono_r, bound_monotone, tower_height_monotone,H.
Qed.
Lemma beta_mass_monotone R S M : R <= S -> beta_mass_bound R M <= beta_mass_bound S M.
Proof.
  intro H; unfold beta_mass_bound; apply Nat.add_le_mono_r, Nat.mul_le_mono_l,
    span_mass_monotone,H.
Qed.

Lemma weak_target_nodes w : forall n (t u : Term nat n),
  witness_target t w = Some u -> nodes u <= nodes t ^ 2.
Proof.
  induction w as [da dx|w IH]; intros n t u E; destruct t; try discriminate.
  - destruct t1; try discriminate; inversion E; subst.
    eapply Nat.le_trans; [apply nodes_subst |]; cbn [nodes Nat.pow]; nia.
  - cbn [witness_target] in E; destruct (witness_target t1 w) as [v|] eqn:EV;
      try discriminate; inversion E; subst.
    specialize (IH _ _ _ EV); cbn [nodes Nat.pow] in *; nia.
Qed.

Theorem weak_cached w : forall n (t v : Term nat n),
  witness_target t w = Some v -> forall G T (P : CertificateFor G t T) H R M,
  valid_environment G H -> cached (raw P) -> budget P R ->
  certificate_mass (raw P) <= M -> context_mass G <= M ->
  exists P' : CertificateFor G v T,
    cached (raw P') /\ budget P' (3*R) /\
    height (raw P') <= 3*height (raw P)+3 /\
    certificate_mass (raw P') <= certificate_mass (raw P)*beta_mass_bound R M.
Proof.
  induction w as [da dx|w IH]; intros n t v ET G T P H R M HH HP HR HM HG.
  - destruct t; try discriminate; destruct t1; try discriminate.
    inversion ET; subst v.
    destruct (beta_cached _ _ _ _ _ _ P H R M HH HP HR HM HG)
      as [P' [HC [HS [HD HB]]]].
    exists P'; repeat split; try assumption.
    pose proof (certificate_mass_positive _ (raw P)); nia.
  - destruct t; try discriminate; cbn [witness_target] in ET.
    destruct (witness_target t1 w) as [f'|] eqn:EF; try discriminate; inversion ET; subst v.
    destruct (application_cached_view _ _ _ _ _ P R (cached_core _ _ HP) HR)
      as [A [B [PF [PU [j [HJ [HF [HU [HBT [HDF [HDU [HMP [CF CU]]]]]]]]]]]]].
    assert (MF : certificate_mass (raw PF) <= M) by lia.
    assert (MU : certificate_mass (raw PU) <= M) by lia.
    destruct (IH _ _ _ EF _ _ PF H (R-j) M HH CF HF MF HG)
      as [PF' [CF' [HF' [HDF' MF']]]].
    destruct (available_classifier _ _ _ _ P H R HH HP HR)
      as [r [PC [HC [HDC [MC EC]]]]].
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
    + change (cached (raw PF') /\ cached (raw PU)); split; assumption.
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

End CertificateCachedWeakReduction.
Print Assumptions CertificateCachedWeakReduction.weak_target_nodes.
Print Assumptions CertificateCachedWeakReduction.weak_cached.
