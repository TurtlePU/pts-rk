(** Compact paths are assembled and serialized, then fed to the existing
    classifier query. The source-length bound includes both constructions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  CertificateFocusedClassifier CertificateQueryEncoding CertificateEndpointProfiles
  PositiveNormalizationReductionProfile ScopedTermZipper ScopedQueryMoves ScopedQueryExecution
  ScopedQueryEncoding ScopedQueryAssembly WorkerReachability ExplicitCompilerPayloadCache ProofBinaryCodec
  BinaryTransportBounds BinaryTraversalQueries BinaryProducerQueries ElementaryTowerEnvelopes
  SourceReadbackWitnesses PositiveNormalizationSuppliedTower.
Module BinaryQueryConstruction.
Import NativeProofCodes.NativeProofCodes CertificateFocusedClassifier.CertificateFocusedClassifier
  CertificateQueryEncoding.CertificateQueryEncoding CertificateEndpointProfiles.CertificateEndpointProfiles
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  ScopedTermZipper.ScopedTermZipper ScopedQueryMoves.ScopedQueryMoves ScopedQueryExecution.ScopedQueryExecution
  ScopedQueryEncoding.ScopedQueryEncoding ScopedQueryAssembly.ScopedQueryAssembly WorkerReachability.WorkerReachability
  ExplicitCompilerPayloadCache.ExplicitCompilerPayloadCache ElementaryTowerEnvelopes.ElementaryTowerEnvelopes
  PositiveNormalizationSuppliedTower.PositiveNormalizationSuppliedTower.

Lemma compact_query xs fuel src :
  BinaryTraversalQueries.run (map compact xs) fuel src=BinaryTraversalQueries.run xs fuel src.
Proof. unfold BinaryTraversalQueries.run;now rewrite compact_execution. Qed.
Definition run xs fuel src : (code*option answer)*nat:=
  let a:=assemble xs Datatypes.nil in let q:=quote_path xs in
  let r:=BinaryTraversalQueries.run (fst a) fuel src in
  ((snd (fst q),fst r),2+snd a+snd q+snd r).
Theorem run_value xs fuel src : fst (run xs fuel src)=
  (encode_actions (map compact xs),fst (BinaryTraversalQueries.run xs fuel src)).
Proof. unfold run;rewrite assemble_value,quote_path_value;cbn [List.app fst snd];now rewrite compact_query. Qed.

Definition resource_bound L:=tower (cubic_height 8 1100 L) 2.
Definition resource_expression:=
  let s:=Input 0 in let b:=Input 1 in let ss:=Sum s s in
  let code:=Sum (Constant 1) (Product ss (Sum (Product (Constant 3) s) (Constant 3))) in
  Sum (Sum (Sum (Constant 2) (Product (Constant 4) code))
    (Product ss (Sum ss (Constant 3)))) b.
Lemma resources L :
  let s:=BinaryTransportBounds.source_profile L in
  2+4*(1+(s+s)*(3*s+3))+(s+s)*(s+s+3)+BinaryTraversalQueries.resource_bound L<=resource_bound L.
Proof.
  intro s.
  assert (HS : s<=tower (cubic_height 8 900 L) 8).
  { unfold s,BinaryTransportBounds.source_profile.
    eapply Nat.le_trans;[apply SourceReadbackWitnesses.seed_absorption|].
    eapply Nat.le_trans with (m:=tower (L+5+(8*(L+1)^2+2)) 8).
    - apply tower_monotone;lia.
    - apply tower_height_monotone;unfold cubic_height;cbn [Nat.pow];nia. }
  assert (HB : BinaryTraversalQueries.resource_bound L<=tower (cubic_height 8 900 L) 8).
  { unfold BinaryTraversalQueries.resource_bound;apply tower_monotone;lia. }
  pose proof (expression_bound resource_expression (cubic_height 8 900 L) 8
    (fun i=>match i with 0=>s|_=>BinaryTraversalQueries.resource_bound L end)
    ltac:(intros [|i];assumption) ltac:(cbn [resource_expression constants];lia)) as H.
  change (2+4*(1+(s+s)*(3*s+3))+(s+s)*(s+s+3)+BinaryTraversalQueries.resource_bound L<=
    tower (cubic_height 8 900 L+3*depth resource_expression) (8+depth resource_expression)) in H.
  eapply Nat.le_trans;[exact H|];eapply Nat.le_trans;
    [apply envelope_mono with (b:=32);cbn [resource_expression depth];lia|].
  eapply Nat.le_trans;[apply SourceReadbackWitnesses.seed_absorption|].
  unfold resource_bound;apply tower_height_monotone;unfold cubic_height;lia.
Qed.
Lemma previous_bound L : BinaryTraversalQueries.resource_bound L<=resource_bound L.
Proof. unfold BinaryTraversalQueries.resource_bound,resource_bound;apply tower_height_monotone;unfold cubic_height;lia. Qed.

Theorem binary_construct c HC t A E p xs x ps : ProofBinaryCodec.decode p=Some c ->
  fst (execute xs (Focus Top (subject (ready_translation c HC t A E))))=Some (x,ps) ->
  let L:=ProofBinaryCodec.bitlength p in let src:=ready_translation c HC t A E in
  exists a pathcode,
    fst (run xs (BinaryProducerQueries.fuel L) src)=(pathcode,Some a) /\
    decode_actions pathcode=Some (fst (assemble xs Datatypes.nil)) /\
    fst (execute (fst (assemble xs Datatypes.nil)) (Focus Top (subject src)))=Some (x,ps) /\
    answer_valid a /\ answer_rank a<=L+4 /\ code_size (encode_answer a)<=resource_bound L /\
    code_size pathcode<=resource_bound L /\ snd (run xs (BinaryProducerQueries.fuel L) src)<=resource_bound L.
Proof.
  intros HD EX L src.
  destruct (BinaryTraversalQueries.binary_execution c HC t A E p xs x ps HD EX)
    as [a [EA [VA [RA [CA WA]]]]];fold L src in EA,RA,CA,WA.
  pose proof (BinaryTransportBounds.binary_profile c HC t A E p HD) as HP;fold L src in HP.
  set (s:=BinaryTransportBounds.source_profile L) in *.
  pose proof (execution_code xs 0 (Focus Top (subject src)) x ps s s HP EX) as HCp.
  pose proof (executed_action_bound xs 0 (Focus Top (subject src)) x ps s s HP EX) as HL.
  pose proof (quote_path_work xs) as HQ;pose proof (assemble_work xs Datatypes.nil) as HW;cbn [length] in HW.
  pose proof (resources L) as HR;cbn zeta in HR;fold s in HR.
  exists a,(encode_actions (map compact xs)).
  split;[rewrite run_value;unfold BinaryProducerQueries.fuel;rewrite EA;reflexivity|split].
  - rewrite assemble_value;cbn [List.app];apply path_roundtrip.
  - split;[rewrite assemble_value;cbn [List.app];rewrite compact_execution;exact EX|].
    split;[exact VA|split;[exact RA|split]].
    + eapply Nat.le_trans;[exact CA|apply previous_bound].
    + split;[nia|].
      unfold run;rewrite assemble_value;cbn [List.app snd];rewrite compact_query.
      unfold BinaryProducerQueries.fuel;nia.
Qed.

Corollary located_construct c HC t A E p n (G : Ctx nat n) v : ProofBinaryCodec.decode p=Some c ->
  located ε (subject (ready_translation c HC t A E)) G v ->
  let L:=ProofBinaryCodec.bitlength p in let src:=ready_translation c HC t A E in
  exists xs (z : zipper n 0) ps a pathcode,
    scope z ε=G /\ fst (run xs (BinaryProducerQueries.fuel L) src)=(pathcode,Some a) /\
    decode_actions pathcode=Some (fst (assemble xs Datatypes.nil)) /\
    fst (execute (fst (assemble xs Datatypes.nil)) (Focus Top (subject src)))=Some (Focus z v,ps) /\
    answer_valid a /\ answer_rank a<=L+4 /\ code_size (encode_answer a)<=resource_bound L /\
    code_size pathcode<=resource_bound L /\ snd (run xs (BinaryProducerQueries.fuel L) src)<=resource_bound L.
Proof.
  intros HD [z [[xs [ps EX]] EG]] L src.
  destruct (binary_construct c HC t A E p xs (Focus z v) ps HD EX) as [a [pc H]].
  exists xs,z,ps,a,pc;split;[exact EG|exact H].
Qed.
Corollary supplied L p B : length_threshold 8 1100<=L -> 2^(L-1)<=p ->
  tower (p/2) 2<=B -> resource_bound L<=B.
Proof. intros;unfold resource_bound;eapply supplied_tower_bounds with (N:=L) (L:=L) (p:=p);eauto. Qed.
Corollary small L : L<length_threshold 8 1100 ->
  resource_bound L<=tower (cubic_height 8 1100 (length_threshold 8 1100)) 2.
Proof. intros;unfold resource_bound;eapply finite_length_bound with (N:=L) (L:=L);eauto. Qed.
End BinaryQueryConstruction.
Print Assumptions BinaryQueryConstruction.binary_construct.
Print Assumptions BinaryQueryConstruction.located_construct.
Print Assumptions BinaryQueryConstruction.supplied.
Print Assumptions BinaryQueryConstruction.small.
