(** One actual transport/filling implementation with complete counted work
    on a supplied accepted parallel trace. Building that trace, the producer
    proof's other grade queries, and actual EA deductions are separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes CertificateMass CertificateSerialization
  CertificateParallelTraces CertificateSkeletonPaths CertificateSkeletonTraceWork CertificateEndpointProfiles
  CertificateEqualityExecution ExplicitCompilerCache ExplicitCompilerPayloadCache ProofBinaryCodec
  BinaryTransportBounds BinaryEqualityExecution BinarySkeletonExecution BinarySkeletonWork
  ElementaryTowerEnvelopes SourceReadbackWitnesses PositiveNormalizationSuppliedTower.

Module BinaryTransportExecution.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateParallelTraces.CertificateParallelTraces CertificateSkeletonTraceWork.CertificateSkeletonTraceWork
  CertificateEndpointProfiles.CertificateEndpointProfiles
  ExplicitCompilerCache.ExplicitCompilerCache ExplicitCompilerPayloadCache.ExplicitCompilerPayloadCache
  ElementaryTowerEnvelopes.ElementaryTowerEnvelopes PositiveNormalizationSuppliedTower.PositiveNormalizationSuppliedTower.

Definition execute fuel (ss : list (instruction 0)) (p : Certificate 0) : option (Certificate 0)*nat :=
  let tr:=follow_run ss ε p in
  match fst tr with
  | None=>(None,1+snd tr)
  | Some q=>let r:=CertificateEqualityExecution.run fuel q in (fst r,1+snd tr+snd r)
  end.
Lemma execute_value fuel ss p : fst (execute fuel ss p)=BinarySkeletonExecution.execute fuel ss p.
Proof.
  unfold execute,BinarySkeletonExecution.execute; rewrite follow_value.
  destruct (CertificateSkeletonPaths.follow ss ε p); reflexivity.
Qed.

Definition resource_bound L:=tower (cubic_height 8 500 L) 2.
Lemma previous_bound L : BinaryEqualityExecution.resource_bound L<=resource_bound L.
Proof. unfold BinaryEqualityExecution.resource_bound,resource_bound;apply tower_height_monotone;unfold cubic_height;lia. Qed.
Lemma combined_bound L : 1+2*BinaryEqualityExecution.resource_bound L<=resource_bound L.
Proof.
  pose proof (expression_bound (Sum (Constant 1) (Product (Constant 2) (Input 0)))
    (cubic_height 8 400 L) 2 (fun _=>BinaryEqualityExecution.resource_bound L)
    ltac:(intro;unfold BinaryEqualityExecution.resource_bound;lia) ltac:(reflexivity)) as H.
  change (1+2*BinaryEqualityExecution.resource_bound L<=tower (cubic_height 8 400 L+6) 4) in H.
  eapply Nat.le_trans; [exact H|];eapply Nat.le_trans; [apply SourceReadbackWitnesses.seed_absorption|].
  unfold resource_bound;apply tower_height_monotone;unfold cubic_height;lia.
Qed.

Theorem binary_execution c HC t A E p ss u : ProofBinaryCodec.decode p=Some c ->
  run ss (subject (ready_translation c HC t A E))=Some u ->
  length ss<=BinaryTransportBounds.source_profile (ProofBinaryCodec.bitlength p) ->
  exists out,
    fst (execute (endpoint_cap (ProofBinaryCodec.bitlength p+4)
      (BinaryTransportBounds.code_bound (ProofBinaryCodec.bitlength p))) ss (ready_translation c HC t A E))=Some out /\
    check ε out=true /\ matches out u (type (ready_translation c HC t A E)) /\
    code_size (encode_certificate out)<=resource_bound (ProofBinaryCodec.bitlength p) /\
    snd (execute (endpoint_cap (ProofBinaryCodec.bitlength p+4)
      (BinaryTransportBounds.code_bound (ProofBinaryCodec.bitlength p))) ss (ready_translation c HC t A E))<=
      resource_bound (ProofBinaryCodec.bitlength p).
Proof.
  intros HD HE HL;set (L:=ProofBinaryCodec.bitlength p).
  destruct (BinarySkeletonExecution.binary_execution c HC t A E p ss u HD HE HL)
    as [out [q [EO [EQ [HCout [HMout [BC BW]]]]]]].
  pose proof (BinarySkeletonWork.binary_follow_work c HC t A E p ss u HD HE HL) as TW.
  pose proof (BinarySkeletonWork.trace_fits L) as TB; fold L in EO,EQ,BC,BW,TW|-*.
  change (BinarySkeletonWork.trace_bound L<=BinaryEqualityExecution.resource_bound L) in TB.
  exists out;split;[rewrite execute_value;exact EO|split;[exact HCout|split;[exact HMout|split]]].
  - eapply Nat.le_trans;[exact BC|apply previous_bound].
  - unfold execute;rewrite follow_value,EQ;cbn [snd].
    eapply Nat.le_trans;[|apply combined_bound];lia.
Qed.

Corollary supplied L p B : length_threshold 8 500<=L -> 2^(L-1)<=p ->
  tower (p/2) 2<=B -> resource_bound L<=B.
Proof. intros;unfold resource_bound;eapply supplied_tower_bounds with (N:=L) (L:=L) (p:=p);eauto. Qed.
Corollary small L : L<length_threshold 8 500 ->
  resource_bound L<=tower (cubic_height 8 500 (length_threshold 8 500)) 2.
Proof. intros;unfold resource_bound;eapply finite_length_bound with (N:=L) (L:=L);eauto. Qed.

End BinaryTransportExecution.
Print Assumptions BinaryTransportExecution.execute_value.
Print Assumptions BinaryTransportExecution.binary_execution.
Print Assumptions BinaryTransportExecution.supplied.
Print Assumptions BinaryTransportExecution.small.
