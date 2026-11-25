(** Classifier coherence through auxiliary normal types. The bounded
    comparison runs the existing original equality worker and avoids the
    old expanded typing-transport comparison tree. Coded auxiliary proof
    construction and the corresponding EA deductions remain separate. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context DefEq.
From PTSrk.NormalizationComplexity Require Import Bounds Rank.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy CertificateSubstitution
  CertificateRankBounds CertificateStructureMass CertificateStructurePackets CertificateEqualityOperations
  CertificateParallelSpans ReadbackSpanCoherence PositiveNormalizationReductionProfile
  NormalizedTypeJudgments NormalizedTypeReduction NormalizedSourcePackets NormalizedCertificateCoverage
  NormalizedPacketAllowance NormalizedCertificateResources CertificateEndpointProfiles
  CertificateProfileEquality NormalOrderEqualityComparison.
Module NormalizedCertificateCoherence.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificateSubstitution.CertificateSubstitution
  CertificateRankBounds.CertificateRankBounds CertificateStructureMass.CertificateStructureMass
  CertificateStructurePackets.CertificateStructurePackets CertificateEqualityOperations.CertificateEqualityOperations
  CertificateParallelSpans.CertificateParallelSpans ReadbackSpanCoherence.ReadbackSpanCoherence
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeReduction.NormalizedTypeReduction
  NormalizedSourcePackets.NormalizedSourcePackets NormalizedCertificateCoverage.NormalizedCertificateCoverage
  NormalizedPacketAllowance.NormalizedPacketAllowance
  NormalizedCertificateResources.NormalizedCertificateResources CertificateEndpointProfiles.CertificateEndpointProfiles
  CertificateProfileEquality.CertificateProfileEquality.

Theorem classifier_grade n (G D : Ctx nat n) p q t u a b k (H : ContextData G D) :
  checked G p t (𝓤 a) -> checked G q u (𝓤 b) -> span k t u -> a=b.
Proof.
  intros HP HQ [v [HT HU]].
  destruct (checked_packet _ _ _ p _ _ H HP) as [P],(checked_packet _ _ _ q _ _ H HQ) as [Q].
  destruct (steps_preserve _ _ _ (path_reduces _ _ _ _ HT) _ _ (packet_sorted _ _ _ _ P)) as [PV],
    (steps_preserve _ _ _ (path_reduces _ _ _ _ HU) _ _ (packet_sorted _ _ _ _ Q)) as [QV].
  exact (grade_unique _ _ _ _ _ PV QV).
Qed.

Corollary witnessed_grade n (G D : Ctx nat n) p q t u a b e (H : ContextData G D) :
  checked G p t (𝓤 a) -> checked G q u (𝓤 b) -> witnessed e t u -> a=b.
Proof. intros HP HQ HE;eapply classifier_grade;[exact H|exact HP|exact HQ|apply witnessed_span,HE]. Qed.

Theorem bounded_comparison n (G D : Ctx nat n) p q t u a b e R M (H : ContextData G D) :
  checked G p t (𝓤 a) -> checked G q u (𝓤 b) -> witnessed e t u ->
  certificate_rank p<=R -> certificate_rank q<=R ->
  maxRankLiteral t<=R -> maxRankLiteral u<=R ->
  ContextLimit (S R) G D -> structure_mass p<=M -> structure_mass q<=M ->
  a=b /\ exists d,
    fst (NormalOrderEqualityComparison.compare (endpoint_cap R M) t u)=Some d /\
    witnessed d t u /\ equality_rank d<=R /\
    CertificateMass.CertificateMass.equality_mass d<=equality_cap (endpoint_cap R M) (endpoint_cap R M) /\
    snd (NormalOrderEqualityComparison.compare (endpoint_cap R M) t u)<=
      NormalOrderEqualityComparison.work_bound (endpoint_cap R M) (endpoint_cap R M) R (n+2*M).
Proof.
  intros HP HQ HE RP RQ Rt Ru HG MP MQ;split.
  - exact (witnessed_grade _ _ _ _ _ _ _ _ _ _ H HP HQ HE).
  - destruct (capped_profiles _ _ _ p R M H (proj1 HP) RP HG MP) as [Pt _],
      (capped_profiles _ _ _ q R M H (proj1 HQ) RQ HG MQ) as [Pu _].
    rewrite (proj1 (proj2 HP)) in Pt;rewrite (proj1 (proj2 HQ)) in Pu.
    assert (EC : def_equiv nat n t u).
    { destruct HE as [HC [ES ET]];rewrite <-ES,<-ET;apply equality_code_sound,HC. }
    destruct (NormalOrderEqualityComparison.compare_profile _ (endpoint_cap R M) (endpoint_cap R M) R t u EC Pt Pu Rt Ru)
      as [d [ED [WD [MD [RD CD]]]]].
    exists d;split;[exact ED|split;[exact WD|split;[exact RD|split;[exact MD|]]]].
    pose proof (subject_mass _ p) as St;pose proof (subject_mass _ q) as Su.
    rewrite (proj1 (proj2 HP)) in St;rewrite (proj1 (proj2 HQ)) in Su.
    eapply Nat.le_trans;[exact CD|];unfold NormalOrderEqualityComparison.work_bound;nia.
Qed.

End NormalizedCertificateCoherence.
Print Assumptions NormalizedCertificateCoherence.classifier_grade.
Print Assumptions NormalizedCertificateCoherence.witnessed_grade.
Print Assumptions NormalizedCertificateCoherence.bounded_comparison.
