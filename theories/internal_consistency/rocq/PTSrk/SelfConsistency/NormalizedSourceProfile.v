(** Bounds for the actual context and root fields of every source packet.
    The budgets depend on raw source fields. Expanded auxiliary proof trees
    are not charged by these bounds and are not assumed to be small. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Rank SortBounds.
From PTSrk.SelfConsistency Require Import CertificateMass
  PositiveNormalizationCertificates PositiveNormalizationReadback
  PositiveNormalizationReductionProfile PositiveNormalizationCertificateHeight
  NormalizedTypeJudgments NormalizedSourcePackets NormalizedSyntaxBounds
  NormalizedPacketBounds NormalizedGradeSupport NormalizedRawGradeSupport
  NormalizedNativeProfile NormalizedReadbackResources.

Module NormalizedSourceProfile.
Import RankEstimate CertificateMass.CertificateMass
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  PositiveNormalizationCertificateHeight.PositiveNormalizationCertificateHeight
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedSourcePackets.NormalizedSourcePackets
  NormalizedSyntaxBounds.NormalizedSyntaxBounds NormalizedPacketBounds.NormalizedPacketBounds
  NormalizedGradeSupport.NormalizedGradeSupport NormalizedRawGradeSupport.NormalizedRawGradeSupport
  NormalizedNativeProfile.NormalizedNativeProfile NormalizedReadbackResources.NormalizedReadbackResources.

Definition source_budget L:=tower (S (2*L)) (2*L+2).

Theorem source_field_support n (G D : Ctx nat n) (H : ContextData G D) t T
  (P : typ D t T) L : ContextLiterals G L -> maxRankLiteral t<=L ->
  context_mass G+nodes t<=L -> typ_supported (2*L) P.
Proof.
  intros HG HT HM.
  pose proof (context_literals _ _ _ H L HG) as HLD.
  pose proof (context_grades _ _ _ H L HG) as HGD.
  assert (HLR : ContextLiterals D (L+context_mass G))
    by (eapply context_literals_mono; [exact HLD|lia]).
  pose proof (raw_support _ _ _ _ P (L+context_mass G) HLR HGD ltac:(lia)) as HP.
  eapply (proj2 supported_mono); [|exact HP]; lia.
Qed.

Theorem source_field_profile n (G D : Ctx nat n) (H : ContextData G D) t T
  (P : typ D t T) L : ContextLiterals G L -> maxRankLiteral t<=L ->
  context_mass G+nodes t<=L -> Profile t (source_budget L) (source_budget L).
Proof.
  intros HG HT HM.
  pose proof (supported_profile _ _ _ _ P (2*L)
    (source_field_support _ _ _ H _ _ P L HG HT HM)) as HP.
  eapply profile_mono; [| |exact HP]; unfold source_budget; apply tower_monotone; lia.
Qed.

Theorem source_field_readback n (G D : Ctx nat n) (H : ContextData G D) t T
  (P : typ D t T) L d N : ContextLiterals G L -> maxRankLiteral t<=L ->
  context_mass G+nodes t<=L -> readN t d=Some N -> nodes N<=source_budget L.
Proof.
  intros HG HT HM HR.
  pose proof (proj2 (readback_profile _ _ _ _ P (2*L) _ _
    (source_field_support _ _ _ H _ _ P L HG HT HM) HR)) as HN.
  eapply Nat.le_trans; [exact HN|]; unfold source_budget; apply tower_monotone; lia.
Qed.

Theorem normalized_context_mass n (G D : Ctx nat n) (H : ContextData G D) :
  forall L,ContextLiterals G L -> context_mass G<=L ->
  context_mass D<=n*(source_budget L+1).
Proof.
  induction H as [|n G D A AN a d H IH PA HC HR PAN]; intros L HG HM.
  - cbn [context_mass]; lia.
  - destruct HG as [HG HA]; cbn [context_mass] in HM |- *.
    pose proof (IH L HG ltac:(lia)) as HD.
    pose proof (source_field_readback _ _ _ H _ _ PA L d AN HG HA ltac:(lia) HR) as HN.
    nia.
Qed.

Theorem packet_field_profile n (G D : Ctx nat n) (H : ContextData G D) t A
  (Q : TypePacket D t A) L : ContextLiterals G L ->
  maxRankLiteral t<=L -> maxRankLiteral A<=L ->
  context_mass G+nodes t+nodes A<=L ->
  Profile t (source_budget L) (source_budget L) /\
  Profile A (source_budget L) (source_budget L) /\
  nodes (normal_type Q)<=source_budget L /\
  context_mass D<=n*(source_budget L+1) /\
  PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds.normal_size (type_certificate Q)<=
    8^(3*(S (source_budget L)*S (source_budget L)+source_budget L)+2).
Proof.
  intros HG HT HA HM.
  pose proof (source_field_profile _ _ _ H _ _ (packet_typing Q) L HG HT ltac:(lia)) as HPt.
  pose proof (source_field_profile _ _ _ H _ _ (raw_type_classifier Q) L HG HA ltac:(lia)) as HPA.
  split; [exact HPt|]; split; [exact HPA|]; split.
  - exact (source_field_readback _ _ _ H _ _ (raw_type_classifier Q) L _ _ HG HA ltac:(lia) (type_readback Q)).
  - split.
    + apply (normalized_context_mass _ _ _ H L HG); lia.
    + apply accepted_normal_profile_bound with (t:=A); [exact (type_checked Q)|exact HPA].
Qed.

End NormalizedSourceProfile.
Print Assumptions NormalizedSourceProfile.source_field_support.
Print Assumptions NormalizedSourceProfile.source_field_profile.
Print Assumptions NormalizedSourceProfile.source_field_readback.
Print Assumptions NormalizedSourceProfile.normalized_context_mass.
Print Assumptions NormalizedSourceProfile.packet_field_profile.
