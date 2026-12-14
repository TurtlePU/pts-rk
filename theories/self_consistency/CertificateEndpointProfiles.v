(** Uniform native profiles for every subject and type of a checked
    certificate, from its literal allowance and typing-structure size. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Typing Preservation Ranks.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime Safety.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateRankBounds CertificateClassifierErasure CertificateClassifierGrades
  CertificateCacheCorrectness CertificateNativeSafety CertificateStructureMass
  CertificateStructurePackets PositiveNormalizationReductionProfile
  PositiveNormalizationMemory PositiveNormalizationMemoryTyping
  PositiveNormalizationMemoryBounds NormalizedNativeProfile.

Module CertificateEndpointProfiles.
Import NativeProofCodes.NativeProofCodes CertificateRankBounds.CertificateRankBounds
  CertificateClassifierErasure.CertificateClassifierErasure CertificateClassifierGrades.CertificateClassifierGrades
  CertificateCacheCorrectness.CertificateCacheCorrectness CertificateNativeSafety.CertificateNativeSafety
  CertificateStructureMass.CertificateStructureMass CertificateStructurePackets.CertificateStructurePackets
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryTyping.PositiveNormalizationMemoryTyping
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds.

Lemma safe_profile n G (t T : Term nat n) R :
  @wf nat RankSorts n G -> @typ nat RankSorts n G t T -> RankSafe G t R ->
  Profile t (tower (S R) (2*nodes t+2)) (tower (S R) (2*nodes t+2)).
Proof.
  intros WG PT HS; apply original_normal_rounds_profile.
  eapply NormalizedNativeProfile.rank_safe_memory_normal; [exact WG|rewrite erase_embed; exact PT|].
  apply memory_safe_embed; exact HS.
Qed.

Definition endpoint_cap R M := tower (R+3) (2*M^2+2).

Theorem endpoint_profiles n (p : Certificate n) G H R M :
  @wf nat RankSorts n G -> check G p=true -> valid_environment G H ->
  context_rank G<=R -> certificate_rank p<=R -> (forall i,result_grade (H i)<=R) ->
  structure_mass p<=M ->
  Profile (subject p) (endpoint_cap R M) (endpoint_cap R M) /\
  Profile (type p) (endpoint_cap R M) (endpoint_cap R M).
Proof.
  intros WG HP HH HG HR HE HM.
  pose proof (subject_mass _ p) as HT; pose proof (type_mass _ p) as HA.
  pose proof (positive _ p) as Hpos.
  pose proof (certificate_safe _ p G H R WG HP HH HG HR HE) as HS.
  pose proof (certificate_type_safe _ p G H R WG HP HH HG HR HE) as HA'.
  pose proof (execution_classifier _ p G H HP HH) as HC.
  pose proof (safe_profile _ _ _ _ _ WG (certificate_sound p G HP) HS) as PT.
  pose proof (safe_profile _ _ _ _ _ WG (checked_typing _ _ _ _ _ HC) HA') as PA.
  assert (BT : tower (S (S R)) (2*nodes (subject p)+2)<=endpoint_cap R M).
  { unfold endpoint_cap; eapply Nat.le_trans with (m:=tower (S (S R)) (2*M^2+2));
      [apply tower_monotone; cbn [Nat.pow] in *; nia|].
    apply tower_height_monotone; lia. }
  assert (BA : tower (S (S (S R))) (2*nodes (type p)+2)<=endpoint_cap R M).
  { unfold endpoint_cap; replace (S (S (S R))) with (R+3) by lia.
    apply tower_monotone; cbn [Nat.pow] in *; nia. }
  split.
  - eapply profile_mono; [exact BT|exact BT|exact PT].
  - eapply profile_mono; [exact BA|exact BA|exact PA].
Qed.
End CertificateEndpointProfiles.
Print Assumptions CertificateEndpointProfiles.endpoint_profiles.
