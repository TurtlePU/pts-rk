(** The finite payload layer survives every finite producer weak path.
    The existing radius/depth/mass recurrence is reused, not duplicated.
    A supplied-tower comparison for this recurrence remains separate. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets
  CertificateMass CertificatePacketMass CertificateClassifierBounds CertificateSpanPackets
  CertificateBetaMass CertificateHereditaryCache CertificateCacheCorrectness
  CertificateCachedWeakPaths CertificatePayloadCache CertificatePayloadWeakReduction PositiveNormalizationCertificates.
Import ListNotations.

Module CertificatePayloadWeakPaths.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateMass.CertificateMass CertificatePacketMass.CertificatePacketMass
  CertificateClassifierBounds.CertificateClassifierBounds CertificateSpanPackets.CertificateSpanPackets
  CertificateBetaMass.CertificateBetaMass CertificateHereditaryCache.CertificateHereditaryCache
  CertificateCacheCorrectness.CertificateCacheCorrectness
  CertificateCachedWeakPaths.CertificateCachedWeakPaths
  CertificatePayloadCache.CertificatePayloadCache CertificatePayloadWeakReduction.CertificatePayloadWeakReduction
  PositiveNormalizationCertificates.PositiveNormalizationCertificates.

Theorem path_ready ws : forall n (t v : Term nat n),
  run ws t = Some v -> forall G T (P : CertificateFor G t T) H R M,
  valid_environment G H -> ready (raw P) -> budget P R ->
  certificate_mass (raw P) <= M -> context_mass G <= M ->
  exists P' : CertificateFor G v T,
    ready (raw P') /\ budget P' (3^(length ws)*R) /\
    height (raw P')+2 <= 3^(length ws)*(height (raw P)+2) /\
    certificate_mass (raw P') <= path_mass (length ws) R M.
Proof.
  induction ws as [|w ws IH]; intros n t v ET G T P H R M HH HP HR HM HG.
  - cbn [run] in ET; inversion ET; subst v.
    exists P; cbn [length Nat.pow path_mass]; split; [exact HP |].
    split; [eapply budget_mono; [exact HR | lia] | split; lia].
  - cbn [run] in ET; destruct (witness_target t w) as [u|] eqn:EU; try discriminate.
    destruct (weak_ready w _ _ _ EU _ _ P H R M HH HP HR HM HG)
      as [Q [CQ [RQ [DQ MQ]]]].
    assert (MQ' : certificate_mass (raw Q) <= next_mass R M).
    { eapply Nat.le_trans; [exact MQ | unfold next_mass; apply Nat.mul_le_mono_r,HM]. }
    assert (GQ : context_mass G <= next_mass R M).
    { eapply Nat.le_trans; [exact HG | apply next_mass_inflationary]. }
    destruct (IH _ _ _ ET _ _ Q H (3*R) (next_mass R M) HH CQ RQ MQ' GQ)
      as [P' [CP [RP [DP MP]]]].
    exists P'; split; [exact CP | split].
    + replace (3^length(w::ws)*R) with (3^length ws*(3*R)) by (cbn [length Nat.pow]; nia).
      exact RP.
    + split; [|exact MP].
      eapply Nat.le_trans; [exact DP |].
      eapply Nat.le_trans with (m := 3^length ws*(3*(height (raw P)+2))).
      * apply Nat.mul_le_mono_l; lia.
      * cbn [length Nat.pow]; nia.
Qed.

End CertificatePayloadWeakPaths.
Print Assumptions CertificatePayloadWeakPaths.path_ready.
