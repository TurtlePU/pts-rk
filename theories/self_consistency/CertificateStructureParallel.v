(** The typing-structure projection of rank-preserving parallel transport.
    Both results concern the same returned ORIGINAL certificate. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets
  CertificateMass CertificateClassifierBounds CertificateSpanPackets CertificateRankBounds
  CertificateParallelTraces CertificateHereditaryCache CertificateCacheCorrectness
  CertificateParallelResource CertificateStructureMass CertificateStructureResource
  CertificateStructureRanks CertificateRankedParallel.

Module CertificateStructureParallel.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateMass.CertificateMass CertificateClassifierBounds.CertificateClassifierBounds
  CertificateSpanPackets.CertificateSpanPackets CertificateRankBounds.CertificateRankBounds
  CertificateParallelTraces.CertificateParallelTraces CertificateHereditaryCache.CertificateHereditaryCache
  CertificateCacheCorrectness.CertificateCacheCorrectness CertificateParallelResource.CertificateParallelResource
  CertificateStructureMass.CertificateStructureMass CertificateStructureResource.CertificateStructureResource
  CertificateStructureRanks.CertificateStructureRanks.

Theorem instruction_cached n (s : instruction n) :
  forall G T (P : CertificateFor G (source s) T) H R M D K,
  valid_environment G H -> cached (raw P) -> budget P R ->
  structure_mass (raw P)+context_mass G+nodes (source s) <= M ->
  nodes (source s) <= K -> height (raw P) <= D ->
  exists P' : CertificateFor G (target s) T,
    cached (raw P') /\ budget P' (4*weight s*(R+1)) /\
    height (raw P') <= 4*weight s*(D+2) /\
    structure_mass (raw P') <= mass_envelope (weight s) (coefficient M K).
Proof.
  intros G T P H R M D K HH HP HR HM HN HD.
  destruct (CertificateRankedParallel.instruction_cached _ s G T P H R M D K
    (Nat.max (context_rank G) (transport_rank (raw P))) HH HP HR HM HN HD
    ltac:(lia) ltac:(lia)) as [Q [HJ HQ]].
  exists Q; exact HQ.
Qed.
End CertificateStructureParallel.
Print Assumptions CertificateStructureParallel.instruction_cached.
