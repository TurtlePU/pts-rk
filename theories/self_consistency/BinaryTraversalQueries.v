(** Construct the root trace and successful focus from actual traversal
    execution. No accepted-trace or successful-focus premise is supplied.
    Connecting every producer invocation to such a traversal remains a
    separate invariant, especially across substitution callbacks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  CertificateScopedFocus CertificateFocusedClassifier CertificateQueryEncoding CertificateTermFocus
  ScopedTermZipper ScopedQueryMoves ScopedQueryExecution ScopedQueryCosts
  ExplicitCompilerPayloadCache ProofBinaryCodec BinaryTransportBounds BinaryTransportQueries
  BinaryTransportExecution CertificateEndpointProfiles ElementaryTowerEnvelopes
  SourceReadbackWitnesses PositiveNormalizationSuppliedTower.

Module BinaryTraversalQueries.
Import NativeProofCodes.NativeProofCodes CertificateScopedFocus.CertificateScopedFocus
  CertificateFocusedClassifier.CertificateFocusedClassifier CertificateQueryEncoding.CertificateQueryEncoding
  CertificateTermFocus.CertificateTermFocus ScopedTermZipper.ScopedTermZipper
  ScopedQueryMoves.ScopedQueryMoves ScopedQueryExecution.ScopedQueryExecution ScopedQueryCosts.ScopedQueryCosts
  ElementaryTowerEnvelopes.ElementaryTowerEnvelopes PositiveNormalizationSuppliedTower.PositiveNormalizationSuppliedTower
  ExplicitCompilerPayloadCache.ExplicitCompilerPayloadCache CertificateEndpointProfiles.CertificateEndpointProfiles.

Theorem binary_reached_query c HC t A E p actions x ps : ProofBinaryCodec.decode p=Some c ->
  fst (execute actions (Focus Top (subject (ready_translation c HC t A E))))=Some (x,ps) ->
  let L:=ProofBinaryCodec.bitlength p in
  let fuel:=endpoint_cap (L+4) (BinaryTransportBounds.code_bound L) in
  let src:=ready_translation c HC t A E in
  exists out y a,
    fst (BinaryTransportExecution.execute fuel (map parallel_of_step ps) src)=Some out /\
    fst (locate (position x) (Place ε out))=Some y /\
    subject_node y=current ε x /\ place_checked y /\
    fst (BinaryTransportQueries.execute_query fuel (map parallel_of_step ps) src (position x))=Some a /\
    answer_valid a /\ answer_rank a<=L+4 /\
    code_size (encode_answer a)<=BinaryTransportQueries.resource_bound L /\
    snd (BinaryTransportQueries.execute_query fuel (map parallel_of_step ps) src (position x))<=
      BinaryTransportQueries.resource_bound L /\
    snd (execute actions (Focus Top (subject src)))<=
      (length actions+1)*(expansion_charge (BinaryTransportBounds.source_profile L)+2).
Proof.
  intros HD EX L fuel src.
  pose proof (BinaryTransportBounds.binary_profile c HC t A E p HD) as HP;fold src L in HP.
  destruct (executed_profile actions _ (Focus Top (subject src)) x ps
    (BinaryTransportBounds.source_profile L) (BinaryTransportBounds.source_profile L) HP EX) as [HL [HN HR]].
  change (CertificateParallelTraces.CertificateParallelTraces.run (map parallel_of_step ps) (subject src)=Some (root x)) in HR.
  assert (HL' : length (map parallel_of_step ps)<=BinaryTransportBounds.source_profile L) by (rewrite map_length;exact HL).
  destruct (BinaryTransportQueries.binary_queries c HC t A E p (map parallel_of_step ps) (root x) HD HR HL')
    as [out [EO [CO [MO HQ]]]];fold L fuel src in EO,MO,HQ.
  assert (HW : walk (position x) (subject_node (Place ε out))=Some (current ε x)).
  { cbn [subject_node];rewrite (proj1 MO);apply position_current. }
  destruct (occurrence_covered (position x) (Place ε out) (current ε x) CO HW) as [y [EY [SY CY]]].
  destruct (HQ (position x)) as [WQ AQ].
  destruct (AQ y EY) as [a [EA [VA [RA CA]]]].
  exists out,y,a;split;[exact EO|split;[exact EY|split;[exact SY|split;[exact CY|]]]].
  split;[exact EA|split;[exact VA|split;[exact RA|split;[exact CA|split;[exact WQ|]]]]].
  apply execute_work with (H:=BinaryTransportBounds.source_profile L);exact HP.
Qed.

Definition resource_bound L:=tower (cubic_height 8 900 L) 2.
Definition resource_expression :=
  let s:=Input 0 in let b:=Input 1 in let one:=Constant 1 in
  let exp:=Sum (Sum (Constant 2) s)
    (Product (Product (Constant 8) (Power (Sum s one) (Constant 4))) s) in
  let traversal:=Sum (Sum (Product (Sum (Sum s s) one) (Sum exp (Constant 2)))
    (Sum one (Product s (Sum s one)))) (Sum s one) in
  Sum (Sum (Constant 3) traversal) b.
Lemma resources L : 3+traversal_charge (BinaryTransportBounds.source_profile L)
  (BinaryTransportBounds.source_profile L)+BinaryTransportQueries.resource_bound L<=resource_bound L.
Proof.
  assert (HS : BinaryTransportBounds.source_profile L<=tower (cubic_height 8 700 L) 8).
  { unfold BinaryTransportBounds.source_profile.
    eapply Nat.le_trans;[apply SourceReadbackWitnesses.seed_absorption|].
    eapply Nat.le_trans with (m:=tower (L+5+(8*(L+1)^2+2)) 8).
    - apply tower_monotone;lia.
    - apply tower_height_monotone;unfold cubic_height;cbn [Nat.pow];nia. }
  assert (HB : BinaryTransportQueries.resource_bound L<=tower (cubic_height 8 700 L) 8).
  { unfold BinaryTransportQueries.resource_bound;apply tower_monotone;lia. }
  pose proof (expression_bound resource_expression (cubic_height 8 700 L) 8
    (fun i=>match i with 0=>BinaryTransportBounds.source_profile L|_=>BinaryTransportQueries.resource_bound L end)
    ltac:(intros [|i];assumption) ltac:(reflexivity)) as H.
  change (3+traversal_charge (BinaryTransportBounds.source_profile L)
    (BinaryTransportBounds.source_profile L)+BinaryTransportQueries.resource_bound L<=
    tower (cubic_height 8 700 L+3*depth resource_expression) (8+depth resource_expression)) in H.
  eapply Nat.le_trans;[exact H|];eapply Nat.le_trans;
    [apply envelope_mono with (b:=32);cbn [resource_expression depth];lia|].
  eapply Nat.le_trans;[apply SourceReadbackWitnesses.seed_absorption|].
  unfold resource_bound;apply tower_height_monotone;unfold cubic_height;lia.
Qed.
Lemma previous_bound L : BinaryTransportQueries.resource_bound L<=resource_bound L.
Proof. unfold BinaryTransportQueries.resource_bound,resource_bound;apply tower_height_monotone;unfold cubic_height;lia. Qed.

Definition run actions fuel (src : Certificate 0) : option answer*nat :=
  let e:=execute actions (Focus Top (subject src)) in
  match fst e with
  | None=>(None,1+snd e)
  | Some (x,ps)=>let tr:=trace_run ps in let addr:=position_run x in
    let q:=BinaryTransportQueries.execute_query fuel (fst tr) src (fst addr) in
    (fst q,3+snd e+snd tr+snd addr+snd q)
  end.

Theorem binary_execution c HC t A E p actions x ps : ProofBinaryCodec.decode p=Some c ->
  fst (execute actions (Focus Top (subject (ready_translation c HC t A E))))=Some (x,ps) ->
  let L:=ProofBinaryCodec.bitlength p in
  let fuel:=endpoint_cap (L+4) (BinaryTransportBounds.code_bound L) in
  let src:=ready_translation c HC t A E in
  exists a,fst (run actions fuel src)=Some a /\ answer_valid a /\ answer_rank a<=L+4 /\
    code_size (encode_answer a)<=resource_bound L /\ snd (run actions fuel src)<=resource_bound L.
Proof.
  intros HD EX L fuel src.
  destruct (binary_reached_query c HC t A E p actions x ps HD EX)
    as [out [y [a [EO [EY [SY [CY [EA [VA [RA [CA [WQ WT]]]]]]]]]]]];
    fold L fuel src in EX,EO,EY,EA,RA,CA,WQ,WT.
  pose proof (BinaryTransportBounds.binary_profile c HC t A E p HD) as HP;fold L src in HP.
  pose proof (traversal_work actions _ (Focus Top (subject src)) x ps
    (BinaryTransportBounds.source_profile L) (BinaryTransportBounds.source_profile L) HP EX) as HW.
  exists a;unfold run;rewrite EX;cbn [fst snd];rewrite trace_value,position_value.
  split;[exact EA|split;[exact VA|split;[exact RA|split]]].
  - eapply Nat.le_trans;[exact CA|apply previous_bound].
  - eapply Nat.le_trans;[|apply resources];lia.
Qed.

Corollary supplied L p B : length_threshold 8 900<=L -> 2^(L-1)<=p ->
  tower (p/2) 2<=B -> resource_bound L<=B.
Proof. intros;unfold resource_bound;eapply supplied_tower_bounds with (N:=L) (L:=L) (p:=p);eauto. Qed.
Corollary small L : L<length_threshold 8 900 ->
  resource_bound L<=tower (cubic_height 8 900 (length_threshold 8 900)) 2.
Proof. intros;unfold resource_bound;eapply finite_length_bound with (N:=L) (L:=L);eauto. Qed.

End BinaryTraversalQueries.
Print Assumptions BinaryTraversalQueries.binary_reached_query.
Print Assumptions BinaryTraversalQueries.binary_execution.
Print Assumptions BinaryTraversalQueries.supplied.
Print Assumptions BinaryTraversalQueries.small.
