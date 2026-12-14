(** Packet operations used by cached parallel transport. The bounds concern
    the literal original constructors, including their annotation fields. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateSubstitution CertificateEqualityOperations CertificatePackets
  CertificateClassifierBounds CertificateMass CertificatePacketMass
  CertificateHereditaryCache CertificateBetaTransport CertificateParallelResource.

Module CertificateParallelPackets.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution CertificateEqualityOperations.CertificateEqualityOperations
  CertificatePackets.CertificatePackets CertificateClassifierBounds.CertificateClassifierBounds
  CertificateMass.CertificateMass CertificatePacketMass.CertificatePacketMass
  CertificateHereditaryCache.CertificateHereditaryCache
  CertificateBetaTransport.CertificateBetaTransport CertificateParallelResource.CertificateParallelResource.

Lemma binder_cached n G A A' a t T
  (PA : @CertificateFor n G A (𝓤 a)) e (HE : witnessed e A A')
  (P : CertificateFor (G & A) t T) :
  cached (raw P) -> cached (raw (binder_certificate PA e HE P)).
Proof.
  intro HP; cbn [binder_certificate raw]; apply replacement_cached; [exact HP |].
  intro i; dependent elimination i as [fzero | fsucc j]; exact I.
Qed.

Lemma binder_height n G A A' a t T
  (PA : @CertificateFor n G A (𝓤 a)) e (HE : witnessed e A A')
  (P : CertificateFor (G & A) t T) :
  height (raw (binder_certificate PA e HE P)) <= height (raw P)+S (height (raw PA)).
Proof.
  cbn [binder_certificate raw]; apply replaced_height.
  intro i; dependent elimination i as [fzero | fsucc j].
  - cbn [fin_match conversion_certificate variable_certificate weaken_packet raw height].
    rewrite renamed_height; lia.
  - cbn [fin_match variable_certificate raw height]; lia.
Qed.

Lemma conversion_mass n G t A T r (P : @CertificateFor n G t A)
  (PC : CertificateFor G T (𝓤 r)) e HE B E :
  nodes t <= B -> nodes A <= B -> nodes T <= B ->
  certificate_mass (raw PC) <= B -> equality_mass e <= E ->
  certificate_mass (raw (conversion_certificate P PC e HE)) <=
    certificate_mass (raw P)+4*B+E+1.
Proof. intros; cbn [conversion_certificate raw certificate_mass]; lia. Qed.

Lemma binder_mass n G A A' a t T
  (PA : @CertificateFor n G A (𝓤 a)) e (HE : witnessed e A A')
  (P : CertificateFor (G & A) t T) B E C :
  context_mass G <= B -> nodes A <= B -> nodes A' <= B ->
  certificate_mass (raw PA) <= B -> equality_mass e <= E ->
  8*B+E+12 <= C ->
  certificate_mass (raw (binder_certificate PA e HE P)) <=
    certificate_mass (raw P)*(certificate_mass (raw P)+C).
Proof.
  intros; eapply Nat.le_trans; [apply binder_packet_mass |].
  apply Nat.mul_le_mono_l; lia.
Qed.

Lemma beta_mass_fields n G Ann body T u A U a r
  (PA : @CertificateFor n G Ann (𝓤 a)) (PB : CertificateFor (G & Ann) body T)
  (PU : CertificateFor G u A) (PC : CertificateFor G U (𝓤 r)) d HD e HE B E C :
  context_mass G <= B -> nodes Ann <= B -> nodes u <= B -> nodes A <= B ->
  nodes (body ◁ u) <= B -> nodes (T ◁ u) <= B -> nodes U <= B ->
  certificate_mass (raw PA) <= B -> certificate_mass (raw PC) <= B ->
  equality_mass d <= E -> equality_mass e <= E ->
  64*(B+E+1) <= C ->
  certificate_mass (raw (beta_packet PA PB PU PC d HD e HE)) <=
    certificate_mass (raw PB)*
      (certificate_mass (raw PU)+2*C+(B+1)*certificate_mass (raw PB))+C.
Proof.
  intros HG HAnn Hu HA Hout Htype HU HPA HPC HD' HE' HC.
  pose (PU' := conversion_certificate PU PA d HD).
  assert (Harg : certificate_mass (raw PU') <= certificate_mass (raw PU)+4*B+E+1)
    by (apply conversion_mass; assumption).
  pose proof (substitution_packet_mass _ _ _ _ _ _ PB PU') as HS.
  assert (Hsub : certificate_mass (raw (substitution_certificate PB PU')) <=
    certificate_mass (raw PB)*
      (certificate_mass (raw PU)+2*C+(B+1)*certificate_mass (raw PB))).
  { eapply Nat.le_trans; [exact HS |].
    apply Nat.mul_le_mono_l.
    assert (HH : S (nodes u)*certificate_mass (raw PB) <=
      (B+1)*certificate_mass (raw PB)) by (apply Nat.mul_le_mono_r; lia).
    lia. }
  unfold beta_packet; fold PU'.
  eapply Nat.le_trans with (m :=
    certificate_mass (raw (substitution_certificate PB PU'))+4*B+E+1).
  - apply conversion_mass; assumption.
  - lia.
Qed.

End CertificateParallelPackets.
Print Assumptions CertificateParallelPackets.binder_cached.
Print Assumptions CertificateParallelPackets.binder_height.
Print Assumptions CertificateParallelPackets.beta_mass_fields.
