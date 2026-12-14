(** Actual scoped classifier queries on the returned binary-source transport.
    Bounds include the whole answer code and transport/filling/query work.
    A successful focus is still supplied: coverage of the producer's actual
    calls and independent internal coherence are not asserted here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes CertificatePackets
  CertificateMass CertificateStructureMass CertificateRankBounds CertificateRewitnessing
  CertificatePayloadCache CertificateTypingSkeleton CertificateSkeletonReady CertificateEqualityExecution
  CertificateEqualityInvariants CertificateSkeletonPaths CertificateSkeletonTraceWork
  CertificateEndpointProfiles CertificateScopedFocus CertificateFocusedClassifier CertificateQueryEncoding
  CertificateParallelTraces ExplicitCompilerPayloadCache ProofBinaryCodec BinaryTransportBounds
  BinarySkeletonExecution BinaryTransportExecution ElementaryTowerEnvelopes SourceReadbackWitnesses
  PositiveNormalizationSuppliedTower.

Module BinaryTransportQueries.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets CertificateMass.CertificateMass
  CertificateStructureMass.CertificateStructureMass CertificateRankBounds.CertificateRankBounds
  CertificatePayloadCache.CertificatePayloadCache CertificateTypingSkeleton.CertificateTypingSkeleton
  CertificateSkeletonReady.CertificateSkeletonReady CertificateScopedFocus.CertificateScopedFocus
  CertificateFocusedClassifier.CertificateFocusedClassifier CertificateQueryEncoding.CertificateQueryEncoding
  CertificateEndpointProfiles.CertificateEndpointProfiles ExplicitCompilerPayloadCache.ExplicitCompilerPayloadCache
  ElementaryTowerEnvelopes.ElementaryTowerEnvelopes PositiveNormalizationSuppliedTower.PositiveNormalizationSuppliedTower.

Theorem execute_ready fuel ss p out : ready p ->
  fst (BinaryTransportExecution.execute fuel ss p)=Some out -> ready out.
Proof.
  intros HP;unfold BinaryTransportExecution.execute;rewrite CertificateSkeletonTraceWork.follow_value.
  destruct (CertificateSkeletonPaths.follow ss ε p) as [q|] eqn:EQ;cbn [fst];[|discriminate].
  apply CertificateEqualityInvariants.run_ready.
  exact (follow_ready _ ss ε p q HP EQ).
Qed.

Theorem binary_output_rank c HC t A E p ss u out : ProofBinaryCodec.decode p=Some c ->
  CertificateParallelTraces.run ss (subject (ready_translation c HC t A E))=Some u ->
  length ss<=BinaryTransportBounds.source_profile (ProofBinaryCodec.bitlength p) ->
  fst (BinaryTransportExecution.execute (endpoint_cap (ProofBinaryCodec.bitlength p+4)
    (BinaryTransportBounds.code_bound (ProofBinaryCodec.bitlength p))) ss (ready_translation c HC t A E))=Some out ->
  certificate_rank out<=ProofBinaryCodec.bitlength p+4.
Proof.
  intros HD HE HL EO.
  destruct (BinarySkeletonExecution.binary_follow c HC t A E p ss u HD HE HL) as [Q [EQ [RQ MQ]]].
  unfold BinaryTransportExecution.execute in EO;rewrite CertificateSkeletonTraceWork.follow_value,EQ in EO.
  cbn [fst] in EO.
  pose proof (CertificateEqualityInvariants.run_rank _ _ _ _ EO) as RO.
  pose proof (strip_rank _ (raw Q));lia.
Qed.

Definition resource_bound L:=tower (cubic_height 8 700 L) 2.
Definition resource_expression :=
  let b:=Input 0 in let r:=Input 1 in
  Sum (Sum (Sum b (Constant 2)) (Product (Constant 3) (Power (Sum b (Constant 1)) (Constant 2))))
    (Product (Constant 64) (Product (Sum (Sum r b) (Constant 1)) (Sum b (Constant 1)))).

Lemma resources L :
  let B:=BinaryTransportExecution.resource_bound L in
  B+2+3*(B+1)^2+64*(L+4+B+1)*(B+1)<=resource_bound L.
Proof.
  intro B.
  assert (HB : B<=tower (cubic_height 8 500 L) 64).
  { unfold B,BinaryTransportExecution.resource_bound;apply tower_monotone;lia. }
  assert (HR : L+4<=tower (cubic_height 8 500 L) 64).
  { pose proof (SourceReadbackWitnesses.seed_absorption 0 (L+4)) as H.
    cbn [tower Nat.add] in H.
    eapply Nat.le_trans;[exact H|];eapply Nat.le_trans with (m:=tower (L+4) 64).
    - apply tower_monotone;lia.
    - apply tower_height_monotone;unfold cubic_height;cbn [Nat.pow];nia. }
  pose proof (expression_bound resource_expression (cubic_height 8 500 L) 64
    (fun i=>match i with 0=>B|_=>L+4 end) ltac:(intros [|i];assumption)
    ltac:(reflexivity)) as H.
  change (B+2+3*(B+1)^2+64*((L+4+B+1)*(B+1))<=
    tower (cubic_height 8 500 L+3*depth resource_expression) (64+depth resource_expression)) in H.
  replace (64*(L+4+B+1)*(B+1)) with (64*((L+4+B+1)*(B+1))) by nia.
  eapply Nat.le_trans;[exact H|];eapply Nat.le_trans;
    [apply envelope_mono with (b:=32);cbn [resource_expression depth];lia|].
  eapply Nat.le_trans;[apply SourceReadbackWitnesses.seed_absorption|].
  unfold resource_bound;apply tower_height_monotone;unfold cubic_height;lia.
Qed.

Definition execute_query fuel ss p path : option answer*nat :=
  let e:=BinaryTransportExecution.execute fuel ss p in
  match fst e with None=>(None,snd e)|Some out=>let q:=query path (Place ε out) in
    (fst q,snd e+snd q) end.

Theorem binary_queries c HC t A E p ss u : ProofBinaryCodec.decode p=Some c ->
  CertificateParallelTraces.run ss (subject (ready_translation c HC t A E))=Some u ->
  length ss<=BinaryTransportBounds.source_profile (ProofBinaryCodec.bitlength p) ->
  let fuel:=endpoint_cap (ProofBinaryCodec.bitlength p+4)
    (BinaryTransportBounds.code_bound (ProofBinaryCodec.bitlength p)) in
  let src:=ready_translation c HC t A E in
  exists out,
    fst (BinaryTransportExecution.execute fuel ss src)=Some out /\
    check ε out=true /\ matches out u (type src) /\
    forall path,
      snd (execute_query fuel ss src path)<=resource_bound (ProofBinaryCodec.bitlength p) /\
      (forall y,fst (locate path (Place ε out))=Some y ->
        exists a,fst (execute_query fuel ss src path)=Some a /\ answer_valid a /\
          answer_rank a<=ProofBinaryCodec.bitlength p+4 /\
          code_size (encode_answer a)<=resource_bound (ProofBinaryCodec.bitlength p)).
Proof.
  intros HD HE HL fuel src;set (L:=ProofBinaryCodec.bitlength p).
  destruct (BinaryTransportExecution.binary_execution c HC t A E p ss u HD HE HL)
    as [out [EO [CO [MO [BO WO]]]]];fold fuel src L in EO,MO,BO,WO.
  assert (RO : certificate_rank out<=L+4).
  { eapply binary_output_rank;[exact HD|exact HE|exact HL|exact EO]. }
  assert (RE : ready out) by (eapply execute_ready;[apply translation_ready|exact EO]).
  pose proof (certificate_mass_encoded _ out) as MF.
  pose proof (full_mass _ out) as MS.
  pose proof (resources L) as RB;cbn zeta in RB.
  exists out;split;[exact EO|split;[exact CO|split;[exact MO|]]].
  intro path;pose proof (query_work path (Place ε out)) as QW.
  change (snd (query path (Place ε out))<=2+3*(structure_mass out+1)^2) in QW.
  unfold execute_query;rewrite EO;cbn [fst snd];split.
  - assert ((structure_mass out+1)^2<=(BinaryTransportExecution.resource_bound L+1)^2)
      by (apply Nat.pow_le_mono_l;lia).
    lia.
  - intros y EY;destruct (query_available path (Place ε out) y RE EY) as [a EA].
    destruct (query_answer path (Place ε out) a CO RE EA) as [VA [MA RA]].
    pose proof (query_full_mass path (Place ε out) a EA) as FA.
    cbn [place_full_mass place_rank context_mass context_rank] in FA,RA.
    exists a;split;[exact EA|split;[exact VA|split;[lia|]]].
    pose proof (answer_code_cap a (L+4) (BinaryTransportExecution.resource_bound L) ltac:(lia) ltac:(lia)) as CA.
    lia.
Qed.

Corollary supplied L p B : length_threshold 8 700<=L -> 2^(L-1)<=p ->
  tower (p/2) 2<=B -> resource_bound L<=B.
Proof. intros;unfold resource_bound;eapply supplied_tower_bounds with (N:=L) (L:=L) (p:=p);eauto. Qed.
Corollary small L : L<length_threshold 8 700 ->
  resource_bound L<=tower (cubic_height 8 700 (length_threshold 8 700)) 2.
Proof. intros;unfold resource_bound;eapply finite_length_bound with (N:=L) (L:=L);eauto. Qed.

End BinaryTransportQueries.
Print Assumptions BinaryTransportQueries.execute_ready.
Print Assumptions BinaryTransportQueries.binary_output_rank.
Print Assumptions BinaryTransportQueries.binary_queries.
Print Assumptions BinaryTransportQueries.supplied.
Print Assumptions BinaryTransportQueries.small.
