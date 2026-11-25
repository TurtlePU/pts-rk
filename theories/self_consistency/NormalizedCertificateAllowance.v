(** The original six-rule certificate's literals bound both endpoint
    allowances and its classifier grade. No proof-depth multiplier occurs. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy CertificateSubstitution
  CertificateRankBounds PositiveNormalizationReadback NormalizationReadbackScripts
  PositiveNormalizationReductionProfile NormalizedTypeJudgments NormalizedSourcePackets
  NormalizedSourceCoverage NormalizedCertificateCoverage NormalizedRedexAllowance
  NormalizedMemoryDescent NormalizedPacketAllowance.
Module NormalizedCertificateAllowance.
Import NativeProofCodes.NativeProofCodes CertificateSubstitution.CertificateSubstitution
  CertificateRankBounds.CertificateRankBounds
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedSourcePackets.NormalizedSourcePackets
  NormalizedSourceCoverage.NormalizedSourceCoverage NormalizedCertificateCoverage.NormalizedCertificateCoverage
  NormalizedRedexAllowance.NormalizedRedexAllowance NormalizedMemoryDescent.NormalizedMemoryDescent
  NormalizedPacketAllowance.NormalizedPacketAllowance.

Theorem certificate_limits n (p : Certificate n) : forall (G D : Ctx nat n) R (H : ContextData G D),
  check G p=true -> S (certificate_rank p)<=R -> ContextLimit R G D ->
  forall Q : TypePacket D (subject p) (type p),PacketLimit R Q.
Proof.
  induction p as [n i|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n f u A B p IHp q IHq|
    n t A B a p IHp q IHq e];intros G D R H HC HR HG Q;
    cbn [check] in HC;cbn [subject type] in Q;
    cbn [certificate_rank maximum fold_right] in HR;repeat rewrite andb_true_iff in HC.
  - apply sort_limits;exact (context_wf _ _ _ H).
  - apply term_eqb_correct in HC;subst A;exact (variable_limits _ _ _ _ _ H Q HG).
  - destruct HC as [[[CP CQ] MP] MQ];apply matchesb_correct in MP,MQ.
    destruct MP as [SP TP],MQ as [SQ TQ];rewrite SP,TP in IHp;rewrite SQ,TQ in IHq.
    destruct (certificate_packet _ p _ _ H CP) as [P];rewrite SP,TP in P.
    pose proof (IHp _ _ R H CP (ltac:(lia)) HG P) as HP.
    pose (PA:=packet_sorted _ _ _ _ P).
    assert (HPA : allowance PA<=R) by (unfold PA;rewrite sorted_allowance;exact (proj1 (proj2 HP))).
    destruct (extend_context _ _ _ _ _ H PA) as [AN [da [CA [RA [[PAN] [HA]]]]]].
    assert (HGA : ContextLimit R (G & A) (D & AN)).
    { exact (context_extend_limit _ _ _ _ _ _ _ PA PAN HG
        (proj1 (proj1 readback_formed _ _ _ _ RA)) (ltac:(lia)) HPA). }
    destruct (certificate_packet _ q _ _ HA CQ) as [PBody];rewrite SQ,TQ in PBody.
    pose proof (IHq _ _ R HA CQ (ltac:(lia)) HGA PBody) as HB.
    apply (product_limits _ _ _ _ _ _ _ _ _ PA (packet_sorted _ _ _ _ PBody) RA Q HPA).
    rewrite sorted_allowance;exact (proj1 (proj2 HB)).
  - destruct HC as [[[CP CQ] MP] MQ];apply matchesb_correct in MP,MQ.
    destruct MP as [SP TP],MQ as [SQ TQ];rewrite SP,TP in IHp;rewrite SQ,TQ in IHq.
    destruct (certificate_packet _ p _ _ H CP) as [P];rewrite SP,TP in P.
    pose proof (IHp _ _ R H CP (ltac:(lia)) HG P) as HP.
    pose (PA:=packet_sorted _ _ _ _ P).
    assert (HPA : allowance PA<=R) by (unfold PA;rewrite sorted_allowance;exact (proj1 (proj2 HP))).
    destruct (extend_context _ _ _ _ _ H PA) as [AN [da [CA [RA [[PAN] [HA]]]]]].
    assert (HGA : ContextLimit R (G & A) (D & AN)).
    { exact (context_extend_limit _ _ _ _ _ _ _ PA PAN HG
        (proj1 (proj1 readback_formed _ _ _ _ RA)) (ltac:(lia)) HPA). }
    destruct (certificate_packet _ q _ _ HA CQ) as [PBody];rewrite SQ,TQ in PBody.
    pose proof (IHq _ _ R HA CQ (ltac:(lia)) HGA PBody) as HB.
    exact (lambda_limits _ _ _ _ _ _ _ _ _ PA PAN RA PBody Q HPA (ltac:(lia)) HB).
  - destruct HC as [[[CP CQ] MP] MQ];apply matchesb_correct in MP,MQ.
    destruct MP as [SP TP],MQ as [SQ TQ];rewrite SP,TP in IHp;rewrite SQ,TQ in IHq.
    destruct (certificate_packet _ p _ _ H CP) as [PF],(certificate_packet _ q _ _ H CQ) as [PU].
    rewrite SP,TP in PF;rewrite SQ,TQ in PU.
    exact (application_limits _ _ _ _ _ _ _ PF PU Q
      (IHp _ _ R H CP (ltac:(lia)) HG PF) (IHq _ _ R H CQ (ltac:(lia)) HG PU)).
  - destruct HC as [[[[[[CP CQ] MP] MQ] CE] ES] ET];apply matchesb_correct in MP,MQ.
    destruct MP as [SP TP],MQ as [SQ TQ];rewrite SP,TP in IHp;rewrite SQ,TQ in IHq.
    destruct (certificate_packet _ p _ _ H CP) as [PT],(certificate_packet _ q _ _ H CQ) as [PB].
    rewrite SP,TP in PT;rewrite SQ,TQ in PB.
    pose proof (IHq _ _ R H CQ (ltac:(lia)) HG PB) as HB.
    apply (conversion_limits _ _ _ _ _ _ _ PT (packet_sorted _ _ _ _ PB) Q
      (IHp _ _ R H CP (ltac:(lia)) HG PT) (ltac:(lia))).
    rewrite sorted_allowance;exact (proj1 (proj2 HB)).
Qed.

Theorem endpoint_allowances n (G D : Ctx nat n) (p : Certificate n) R (H : ContextData G D) :
  check G p=true -> S (certificate_rank p)<=R -> ContextLimit R G D ->
  exists Q : TypePacket D (subject p) (type p),PacketLimit R Q.
Proof.
  intros HC HR HG;destruct (certificate_packet _ p _ _ H HC) as [Q].
  exists Q;exact (certificate_limits _ p _ _ R H HC HR HG Q).
Qed.

Theorem endpoint_profiles n (G D : Ctx nat n) (p : Certificate n) R (H : ContextData G D) :
  check G p=true -> S (certificate_rank p)<=R -> ContextLimit R G D ->
  Profile (subject p) (tower (S R) (2*nodes (subject p)+2)) (tower (S R) (2*nodes (subject p)+2)) /\
  Profile (type p) (tower (S R) (2*nodes (type p)+2)) (tower (S R) (2*nodes (type p)+2)).
Proof.
  intros HC HR HG;destruct (endpoint_allowances _ _ _ _ _ H HC HR HG) as [Q [Hb [HT HA]]].
  split;[exact (independent_profile _ _ _ _ (packet_typing Q) _ HT)|
    exact (independent_profile _ _ _ _ (raw_type_classifier Q) _ HA)].
Qed.

Corollary closed_profiles (p : Certificate 0) R : check ε p=true -> S (certificate_rank p)<=R ->
  Profile (subject p) (tower (S R) (2*nodes (subject p)+2)) (tower (S R) (2*nodes (subject p)+2)) /\
  Profile (type p) (tower (S R) (2*nodes (type p)+2)) (tower (S R) (2*nodes (type p)+2)).
Proof. intros HC HR;exact (endpoint_profiles _ _ _ _ _ context_empty HC HR (context_empty_limit R)). Qed.

End NormalizedCertificateAllowance.
Print Assumptions NormalizedCertificateAllowance.certificate_limits.
Print Assumptions NormalizedCertificateAllowance.endpoint_allowances.
Print Assumptions NormalizedCertificateAllowance.endpoint_profiles.
Print Assumptions NormalizedCertificateAllowance.closed_profiles.
