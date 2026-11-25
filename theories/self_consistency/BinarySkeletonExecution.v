(** The actual skeleton trace and equality filler compose on accepted binary
    sources. Complete output codes retain the supplied-tower bound. Only the
    FINAL equality filling work is bounded here; whole transport work and all
    producer-query coverage remain separate obligations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes CertificatePackets
  CertificateMass CertificateSerialization CertificateRankBounds CertificateSpanBudget CertificateSpanPackets
  CertificateHereditaryCache CertificateStructureMass CertificateStructureRanks CertificateStructureResource
  CertificateStructurePaths CertificateTypingSkeleton CertificateSkeletonPaths CertificateEqualityExecution
  CertificateRewitnessing CertificateEndpointProfiles CertificateBoundedRewitnessing
  ExplicitCompilerCache ExplicitCompilerPayloadCache ProofBinaryCodec CertificateParallelTraces
  BinaryTransportBounds BinaryEqualityExecution.

Module BinarySkeletonExecution.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets CertificateMass.CertificateMass
  CertificateRankBounds.CertificateRankBounds CertificateSpanBudget.CertificateSpanBudget CertificateSpanPackets.CertificateSpanPackets
  CertificateStructureMass.CertificateStructureMass CertificateStructureRanks.CertificateStructureRanks
  CertificateStructureResource.CertificateStructureResource CertificateStructurePaths.CertificateStructurePaths
  CertificateTypingSkeleton.CertificateTypingSkeleton CertificateSkeletonPaths.CertificateSkeletonPaths
  CertificateEndpointProfiles.CertificateEndpointProfiles CertificateBoundedRewitnessing.CertificateBoundedRewitnessing
  ExplicitCompilerCache.ExplicitCompilerCache ExplicitCompilerPayloadCache.ExplicitCompilerPayloadCache.

Definition execute fuel (ss : list (CertificateParallelTraces.instruction 0)) (p : Certificate 0) :=
  match follow ss ε p with Some q=>fst (CertificateEqualityExecution.run fuel q)|None=>None end.

Theorem binary_follow c HC t A E p ss u : ProofBinaryCodec.decode p=Some c ->
  CertificateParallelTraces.run ss (subject (ready_translation c HC t A E))=Some u ->
  length ss<=BinaryTransportBounds.source_profile (ProofBinaryCodec.bitlength p) ->
  exists Q : CertificateFor ε u (type (ready_translation c HC t A E)),
    follow ss ε (ready_translation c HC t A E)=Some (strip (raw Q)) /\
    certificate_rank (raw Q)<=ProofBinaryCodec.bitlength p+4 /\
    structure_mass (raw Q)<=BinaryTransportBounds.transported_mass (ProofBinaryCodec.bitlength p).
Proof.
  intros HD HE HL; set (L:=ProofBinaryCodec.bitlength p); set (q:=ready_translation c HC t A E).
  pose proof (BinaryTransportBounds.binary_literal c HC t A E p HD) as HR; fold q L in HR.
  pose proof (BinaryTransportBounds.binary_profile c HC t A E p HD) as HP; fold q L in HP.
  pose proof (binary_ready_mass p c HC t A E HD) as HM; fold q L in HM.
  change (certificate_mass q<=BinaryTransportBounds.cache_mass L) in HM.
  assert (CQ : check ε q=true) by exact (proj1 (ready_translation_checked c HC t A E)).
  pose proof (full_mass _ q) as HTM; pose proof (allowance_bound _ q) as HTR.
  pose (P:=({|raw:=q;raw_checked:=conj CQ (conj eq_refl eq_refl)|} : CertificateFor ε (subject q) (type q))).
  destruct (follow_bounded _ ss _ u ε (type q) P empty_environment (raw_budget q)
    (BinaryTransportBounds.initial_mass L) (BinaryTransportBounds.source_profile L)
    (BinaryTransportBounds.source_profile L) (L+4) HE
    ltac:(intro i;inversion i) (proj1 (translation_ready c HC t A E))
    (checked_supported _ q ε CQ)
    ltac:(change (structure_mass q<=BinaryTransportBounds.initial_mass L);unfold BinaryTransportBounds.initial_mass;lia)
    ltac:(cbn [context_mass];lia) HP ltac:(unfold BinaryTransportBounds.initial_mass;lia)
    ltac:(cbn;lia) ltac:(change (transport_rank q<=L+4);lia)) as [R' [Q [EQ [JQ [CQ' [RQ MQ]]]]]].
  exists Q; split; [exact EQ|split].
  - pose proof (literal_bound _ (raw Q)); lia.
  - eapply Nat.le_trans; [exact MQ|].
    unfold BinaryTransportBounds.transported_mass,path_mass.
    apply Nat.pow_le_mono_r; [unfold BinaryTransportBounds.initial_mass;lia|].
    apply Nat.pow_le_mono_r; [pose proof (exponent_positive (BinaryTransportBounds.source_profile L));lia|exact HL].
Qed.

Theorem binary_execution c HC t A E p ss u : ProofBinaryCodec.decode p=Some c ->
  CertificateParallelTraces.run ss (subject (ready_translation c HC t A E))=Some u ->
  length ss<=BinaryTransportBounds.source_profile (ProofBinaryCodec.bitlength p) ->
  exists out skeleton,
    execute (endpoint_cap (ProofBinaryCodec.bitlength p+4)
      (BinaryTransportBounds.code_bound (ProofBinaryCodec.bitlength p))) ss (ready_translation c HC t A E)=Some out /\
    follow ss ε (ready_translation c HC t A E)=Some skeleton /\
    check ε out=true /\ matches out u (type (ready_translation c HC t A E)) /\
    code_size (encode_certificate out)<=BinaryEqualityExecution.resource_bound (ProofBinaryCodec.bitlength p) /\
    snd (CertificateEqualityExecution.run (endpoint_cap (ProofBinaryCodec.bitlength p+4)
      (BinaryTransportBounds.code_bound (ProofBinaryCodec.bitlength p))) skeleton)<=
      BinaryEqualityExecution.resource_bound (ProofBinaryCodec.bitlength p).
Proof.
  intros HD HE HL; set (L:=ProofBinaryCodec.bitlength p).
  destruct (binary_follow c HC t A E p ss u HD HE HL) as [Q [EQ [RQ MQ]]].
  assert (HM : structure_mass (raw Q)<=BinaryTransportBounds.code_bound L).
  { unfold BinaryTransportBounds.code_bound,BinaryTransportBounds.complete_mass,full_cap; fold L in MQ; nia. }
  destruct (BinaryEqualityExecution.closed_execution L (raw Q) (proj1 (raw_checked Q)) RQ HM)
    as [out [EO [SO [CO [BO [WO PO]]]]]].
  exists out,(strip (raw Q)); split.
  - unfold execute; rewrite EQ,strip_execution; exact EO.
  - split; [exact EQ|split; [exact CO|split]].
    + destruct (CertificateRewitnessing.fields _ _ _ SO) as [ES ET].
      unfold matches; rewrite ES,ET; exact (proj2 (raw_checked Q)).
    + split; [exact BO|rewrite strip_execution; exact WO].
Qed.

End BinarySkeletonExecution.
Print Assumptions BinarySkeletonExecution.binary_follow.
Print Assumptions BinarySkeletonExecution.binary_execution.
