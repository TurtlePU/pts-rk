(** The actual producer histories supply reachable source subjects. Each
    such subject has a costed original classifier query in its exact context.
    This does not yet bound path assembly or prove the three grade equalities. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  CertificateTermFocus CertificateScopedFocus CertificateFocusedClassifier CertificateQueryEncoding
  CertificateEndpointProfiles CertificatePayloadCache ScopedTermZipper ScopedQueryMoves ScopedQueryExecution ScopedQueryCosts
  ExplicitCompilerPayloadCache ProofBinaryCodec BinaryTransportBounds BinaryTransportExecution
  BinaryTransportQueries BinaryTraversalQueries PositiveNormalizationExecutionTrace PositiveNormalizationSourceExecution
  WorkerReachability WorkerHistoryCoverage ProducerHistoryCoverage.

Module BinaryProducerQueries.
Import NativeProofCodes.NativeProofCodes CertificateTermFocus.CertificateTermFocus
  CertificateScopedFocus.CertificateScopedFocus CertificateFocusedClassifier.CertificateFocusedClassifier
  CertificateQueryEncoding.CertificateQueryEncoding CertificateEndpointProfiles.CertificateEndpointProfiles
  CertificatePayloadCache.CertificatePayloadCache ScopedTermZipper.ScopedTermZipper ScopedQueryMoves.ScopedQueryMoves
  ScopedQueryExecution.ScopedQueryExecution ScopedQueryCosts.ScopedQueryCosts
  ExplicitCompilerPayloadCache.ExplicitCompilerPayloadCache PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationSourceExecution.PositiveNormalizationSourceExecution WorkerReachability.WorkerReachability
  WorkerHistoryCoverage.WorkerHistoryCoverage ProducerHistoryCoverage.ProducerHistoryCoverage.

Definition fuel L:=endpoint_cap (L+4) (BinaryTransportBounds.code_bound L).
Definition bounded_query L (src : Certificate 0) (target : node) :=
  exists actions x ps out y a,
    fst (execute actions (Focus Top (subject src)))=Some (x,ps) /\
    fst (BinaryTransportExecution.execute (fuel L) (map parallel_of_step ps) src)=Some out /\
    fst (locate (position x) (Place ε out))=Some y /\ subject_node y=target /\
    place_checked y /\ place_ready y /\ classifier y=Some a /\
    fst (BinaryTraversalQueries.run actions (fuel L) src)=Some a /\
    answer_valid a /\ answer_rank a<=L+4 /\
    code_size (encode_answer a)<=BinaryTraversalQueries.resource_bound L /\
    snd (BinaryTraversalQueries.run actions (fuel L) src)<=BinaryTraversalQueries.resource_bound L.

Theorem located_query c HC t A E p n (G : Ctx nat n) v : ProofBinaryCodec.decode p=Some c ->
  located ε (subject (ready_translation c HC t A E)) G v ->
  bounded_query (ProofBinaryCodec.bitlength p) (ready_translation c HC t A E) (Node G v).
Proof.
  intros HD [z [[actions [ps EX]] EG]].
  set (L:=ProofBinaryCodec.bitlength p);set (src:=ready_translation c HC t A E).
  destruct (BinaryTraversalQueries.binary_reached_query c HC t A E p actions (Focus z v) ps HD EX)
    as [out [y [a [EO [EY [SY [CY [EA [VA [RA [CA [WQ WT]]]]]]]]]]]].
  fold L src in EX,EO,EY,EA,RA,CA,WQ,WT.
  destruct (BinaryTraversalQueries.binary_execution c HC t A E p actions (Focus z v) ps HD EX)
    as [b [EB [VB [RB [CB WB]]]]];fold L src in EB,RB,CB,WB.
  assert (EB' : fst (BinaryTransportQueries.execute_query (fuel L) (map parallel_of_step ps)
    src (position (Focus z v)))=Some b).
  { unfold BinaryTraversalQueries.run in EB;rewrite EX in EB;cbn [fst] in EB.
    rewrite trace_value,position_value in EB;exact EB. }
  unfold fuel in EB';rewrite EA in EB';injection EB' as <-.
  assert (RY : place_ready y).
  { eapply locate_ready;[|exact EY].
    apply BinaryTransportQueries.execute_ready with (fuel:=fuel L) (ss:=map parallel_of_step ps) (p:=src).
    - apply translation_ready.
    - exact EO. }
  assert (AY : classifier y=Some a).
  { unfold BinaryTransportQueries.execute_query in EA;rewrite EO in EA;cbn [fst] in EA.
    unfold query in EA;cbn [fst] in EA;rewrite EY in EA;exact EA. }
  exists actions,(Focus z v),ps,out,y,a.
  split;[exact EX|split;[exact EO|split;[exact EY|split]]].
  - rewrite SY;cbn [current];rewrite EG;reflexivity.
  - split;[exact CY|split;[exact RY|split;[exact AY|split;[exact EB|]]]].
    split;[exact VA|split;[exact RA|split;[exact CB|exact WB]]].
Qed.

Theorem binary_producer_queries c HC t A E p : ProofBinaryCodec.decode p=Some c ->
  let src:=ready_translation c HC t A E in
  covered ε (subject src) (execution (produce_run ε src)) /\
  (forall n (G : Ctx nat n) v,located ε (subject src) G v ->
    bounded_query (ProofBinaryCodec.bitlength p) src (Node G v)).
Proof.
  intros HD src;split.
  - apply source_history_covered;exact (proj1 (ready_translation_checked c HC t A E)).
  - intros n G v HR;apply located_query with (p:=p);assumption.
Qed.

Corollary binary_record c HC t A E p kind fs : ProofBinaryCodec.decode p=Some c ->
  occurs kind fs (execution (produce_run ε (ready_translation c HC t A E))) ->
  located_record ε (subject (ready_translation c HC t A E)) kind fs.
Proof.
  intros HD HO;apply source_record_covered;[exact (proj1 (ready_translation_checked c HC t A E))|exact HO].
Qed.

End BinaryProducerQueries.
Print Assumptions BinaryProducerQueries.located_query.
Print Assumptions BinaryProducerQueries.binary_producer_queries.
Print Assumptions BinaryProducerQueries.binary_record.
