(** Independent auxiliary profiles discharge the EXISTING equality recoder's
    requirements. Output, costs and original certificate syntax are unchanged. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy CertificateSubstitution
  CertificateRankBounds CertificateMass CertificateStructureMass CertificateStructurePackets
  CertificateEndpointProfiles CertificateRewitnessing CertificateBoundedRewitnessing CertificateEqualityExecution
  CertificateEqualityProfiles PositiveNormalizationSourceCoverage PositiveNormalizationReductionProfile
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizedSourcePackets NormalizedSourceCoverage
  NormalizedCertificateCoverage NormalizedRedexAllowance NormalizedPacketAllowance NormalizedCertificateAllowance.
Module NormalizedCertificateResources.
Import NativeProofCodes.NativeProofCodes CertificateSubstitution.CertificateSubstitution
  CertificateRankBounds.CertificateRankBounds CertificateMass.CertificateMass
  CertificateStructureMass.CertificateStructureMass CertificateStructurePackets.CertificateStructurePackets
  CertificateEndpointProfiles.CertificateEndpointProfiles CertificateRewitnessing.CertificateRewitnessing
  CertificateBoundedRewitnessing.CertificateBoundedRewitnessing CertificateEqualityExecution.CertificateEqualityExecution
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts NormalizedSourcePackets.NormalizedSourcePackets
  NormalizedSourceCoverage.NormalizedSourceCoverage NormalizedCertificateCoverage.NormalizedCertificateCoverage
  NormalizedRedexAllowance.NormalizedRedexAllowance NormalizedPacketAllowance.NormalizedPacketAllowance.

Lemma capped_profiles n (G D : Ctx nat n) (p : Certificate n) R M (H : ContextData G D) :
  check G p=true -> certificate_rank p<=R -> ContextLimit (S R) G D -> structure_mass p<=M ->
  Profile (subject p) (endpoint_cap R M) (endpoint_cap R M) /\
  Profile (type p) (endpoint_cap R M) (endpoint_cap R M).
Proof.
  intros HC HR HG HM.
  destruct (NormalizedCertificateAllowance.endpoint_profiles _ _ _ _ (S R) H HC (ltac:(lia)) HG) as [HT HA].
  pose proof (subject_mass _ p) as Ht;pose proof (type_mass _ p) as Ha;pose proof (positive _ p) as Hp.
  assert (Hcap : forall j,j<=M^2 -> tower (S (S R)) (2*j+2)<=endpoint_cap R M).
  { intros j Hj;unfold endpoint_cap;eapply Nat.le_trans with (m:=tower (S (S R)) (2*M^2+2));
      [apply tower_monotone;lia|apply tower_height_monotone;lia]. }
  assert (Bt : tower (S (S R)) (2*nodes (subject p)+2)<=endpoint_cap R M)
    by (apply Hcap;cbn [Nat.pow];nia).
  assert (Ba : tower (S (S R)) (2*nodes (type p)+2)<=endpoint_cap R M)
    by (apply Hcap;eapply Nat.le_trans;[exact Ha|apply Nat.pow_le_mono_l;exact HM]).
  split;[eapply profile_mono;[exact Bt|exact Bt|exact HT]|
    eapply profile_mono;[exact Ba|exact Ba|exact HA]].
Qed.

Lemma checked_extension n (G D : Ctx nat n) p Ann a R (H : ContextData G D) :
  checked G p Ann (𝓤 a) -> certificate_rank p<=R -> a<=R -> ContextLimit (S R) G D ->
  exists AN (HA : ContextData (G & Ann) (D & AN)),ContextLimit (S R) (G & Ann) (D & AN).
Proof.
  intros [HC [ES ET]] HR Ha HG.
  assert (EH : forall Q : TypePacket D Ann (𝓤 a),PacketLimit (S R) Q).
  { intros Q;pose proof (NormalizedCertificateAllowance.certificate_limits _ p _ _ (S R) H HC (ltac:(lia)) HG) as HL.
    rewrite ES,ET in HL;exact (HL Q). }
  destruct (checked_packet _ _ _ p _ _ H (conj HC (conj ES ET))) as [Q].
  pose (PA:=packet_sorted _ _ _ _ Q).
  assert (HA : allowance PA<=S R) by (unfold PA;rewrite sorted_allowance;exact (proj1 (proj2 (EH Q)))).
  destruct (extend_context _ _ _ _ _ H PA) as [AN [da [CA [RA [[PAN] [HGA]]]]]].
  exists AN,HGA;exact (context_extend_limit _ _ _ _ _ _ _ PA PAN HG
    (proj1 (proj1 readback_formed _ _ _ _ RA)) (ltac:(lia)) HA).
Qed.

Theorem checked_requirements n (p : Certificate n) : forall G D R M (H : ContextData G D),
  check G p=true -> certificate_rank p<=R -> ContextLimit (S R) G D -> structure_mass p<=M ->
  requirements p (endpoint_cap R M) (endpoint_cap R M) R.
Proof.
  induction p as [n a|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|n t A B a p IHp q IHq e];
    intros G D R M H HC HR HG HM;cbn [requirements];try exact I.
  - cbn [check] in HC;repeat rewrite andb_true_iff in HC;destruct HC as [[[CP CQ] EP] EQ].
    apply matchesb_correct in EP;cbn [certificate_rank maximum fold_right] in HR;cbn [structure_mass] in HM.
    destruct (checked_extension _ _ _ p _ _ R H (conj CP EP) (ltac:(lia)) (ltac:(lia)) HG) as [AN [HA HGA]].
    split;[exact (IHp G D R M H CP (ltac:(lia)) HG (ltac:(lia)))|
      exact (IHq (G & A) (D & AN) R M HA CQ (ltac:(lia)) HGA (ltac:(lia)))].
  - cbn [check] in HC;repeat rewrite andb_true_iff in HC;destruct HC as [[[CP CQ] EP] EQ].
    apply matchesb_correct in EP;cbn [certificate_rank maximum fold_right] in HR;cbn [structure_mass] in HM.
    destruct (checked_extension _ _ _ p _ _ R H (conj CP EP) (ltac:(lia)) (ltac:(lia)) HG) as [AN [HA HGA]].
    split;[exact (IHp G D R M H CP (ltac:(lia)) HG (ltac:(lia)))|
      exact (IHq (G & A) (D & AN) R M HA CQ (ltac:(lia)) HGA (ltac:(lia)))].
  - cbn [check] in HC;repeat rewrite andb_true_iff in HC;destruct HC as [[[CP CQ] EP] EQ].
    cbn [certificate_rank maximum fold_right] in HR;cbn [structure_mass] in HM.
    split;[exact (IHp G D R M H CP (ltac:(lia)) HG (ltac:(lia)))|
      exact (IHq G D R M H CQ (ltac:(lia)) HG (ltac:(lia)))].
  - cbn [check] in HC;repeat rewrite andb_true_iff in HC;destruct HC as [[[[[[CP CQ] EP] EQ] CE] ES] ET].
    apply matchesb_correct in EP,EQ;apply term_eqb_correct in ES,ET.
    cbn [certificate_rank maximum fold_right] in HR;cbn [structure_mass] in HM.
    split;[exact (IHp G D R M H CP (ltac:(lia)) HG (ltac:(lia)))|].
    split;[exact (IHq G D R M H CQ (ltac:(lia)) HG (ltac:(lia)))|].
    split;[rewrite <-ES,<-ET;apply equality_code_sound,CE|].
    destruct (capped_profiles _ _ _ p R M H CP (ltac:(lia)) HG (ltac:(lia))) as [_ PA],
      (capped_profiles _ _ _ q R M H CQ (ltac:(lia)) HG (ltac:(lia))) as [PB _].
    rewrite (proj2 EP) in PA;rewrite (proj1 EQ) in PB.
    split;[exact PA|split;[exact PB|split;lia]].
Qed.

Theorem executed_certificate n (p : Certificate n) G D R M (H : ContextData G D) :
  check G p=true -> certificate_rank p<=R -> ContextLimit (S R) G D -> structure_mass p<=M ->
  exists q,fst (run (endpoint_cap R M) p)=Some q /\ same_typing n p q /\
    check G q=true /\ certificate_mass q<=full_cap R M /\ certificate_rank q<=R /\
    snd (run (endpoint_cap R M) p)<=CertificateEqualityProfiles.work_cap R M n /\
    PositiveNormalizationSourceCoverage.produce G q=PositiveNormalizationSourceCoverage.produce G p.
Proof.
  intros HC HR HG HM;pose proof (checked_requirements _ _ _ _ _ _ H HC HR HG HM) as HQ.
  destruct (run_complete _ p (endpoint_cap R M) (endpoint_cap R M) R (n+M) HQ HR (ltac:(lia)))
    as [q [EQ [RQ [BQ WQ]]]].
  pose proof (run_sound _ p _ q EQ) as SQ.
  exists q;split;[exact EQ|split;[exact SQ|split;[eapply checker;eassumption|split]]].
  - pose proof (total_mass _ q _ BQ) as MQ;rewrite (structure _ _ _ SQ) in MQ.
    unfold full_cap,witness_cap;eapply Nat.le_trans;[exact MQ|apply Nat.mul_le_mono_r,HM].
  - split;[exact RQ|split].
    + eapply Nat.le_trans;[exact WQ|];unfold CertificateEqualityProfiles.work_cap,work_bound;apply Nat.mul_le_mono_r,HM.
    + apply producer,SQ.
Qed.

Corollary closed_executed (p : Certificate 0) R M :
  check ε p=true -> certificate_rank p<=R -> structure_mass p<=M ->
  exists q,fst (run (endpoint_cap R M) p)=Some q /\ same_typing 0 p q /\
    check ε q=true /\ certificate_mass q<=full_cap R M /\ certificate_rank q<=R /\
    snd (run (endpoint_cap R M) p)<=CertificateEqualityProfiles.work_cap R M 0 /\
    PositiveNormalizationSourceCoverage.produce ε q=PositiveNormalizationSourceCoverage.produce ε p.
Proof. intros HC HR HM;exact (executed_certificate _ p _ _ _ _ context_empty HC HR (context_empty_limit _) HM). Qed.

End NormalizedCertificateResources.
Print Assumptions NormalizedCertificateResources.capped_profiles.
Print Assumptions NormalizedCertificateResources.checked_extension.
Print Assumptions NormalizedCertificateResources.checked_requirements.
Print Assumptions NormalizedCertificateResources.executed_certificate.
Print Assumptions NormalizedCertificateResources.closed_executed.
