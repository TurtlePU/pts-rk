(** One original-binary-length envelope for query paths, local substitution
    and the retained classifiers/lambda casts. Internal auxiliary proof
    construction and EA deduction data remain separate obligations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass CertificateRankBounds
  CertificateQueryEncoding CertificateFocusedClassifier CertificateScopedFocus CertificateTermFocus
  CertificateEndpointProfiles CertificateProfileEquality CertificateWorkEnvelope
  NormalOrderEqualityStep NormalOrderEqualityTrace NormalOrderEqualityComparison
  NormalizedGradeQueries NormalizedScopeResources ScopedTermZipper ScopedQueryMoves ScopedQueryExecution
  BinaryQueryConstruction BinaryTransportBounds BinaryTransportExecution BinaryTransportQueries BinaryTraversalQueries
  ExplicitCompilerPayloadCache ProofBinaryCodec ElementaryTowerEnvelopes SourceReadbackWitnesses PositiveNormalizationSuppliedTower.
Module BinaryGradeQueryBounds.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass CertificateRankBounds.CertificateRankBounds
  CertificateQueryEncoding.CertificateQueryEncoding CertificateFocusedClassifier.CertificateFocusedClassifier
  CertificateScopedFocus.CertificateScopedFocus CertificateTermFocus.CertificateTermFocus
  CertificateEndpointProfiles.CertificateEndpointProfiles CertificateProfileEquality.CertificateProfileEquality
  NormalizedGradeQueries.NormalizedGradeQueries NormalizedScopeResources.NormalizedScopeResources
  ScopedTermZipper.ScopedTermZipper ScopedQueryMoves.ScopedQueryMoves ScopedQueryExecution.ScopedQueryExecution
  ExplicitCompilerPayloadCache.ExplicitCompilerPayloadCache ElementaryTowerEnvelopes.ElementaryTowerEnvelopes
  PositiveNormalizationSuppliedTower.PositiveNormalizationSuppliedTower.

Definition sub_cap M:=20*(M+1)^3.
Definition charge R M n:=
  M+3*(16*(R+n+M+1)*M)+16*(R+n+sub_cap M+1)*sub_cap M+
  16*(R+n+cast_cap R M+1)*cast_cap R M+
  (M+1)*(CertificateWorkEnvelope.worker_work M+1)+
  (2*M+1+NormalOrderEqualityComparison.work_bound (endpoint_cap R M) (endpoint_cap R M) R n).
Definition resource_bound L:=tower (cubic_height 10 2000 L) 2.

Definition seed_expression:=Sum (Product (Constant 2) (Power (Input 0) (Constant 2))) (Constant 2).
Lemma input_caps L :
  let M:=BinaryQueryConstruction.resource_bound L in
  let H:=cubic_height 10 1500 L in
  M<=tower H 128 /\ L+4<=tower H 128 /\ endpoint_cap (L+4) M<=tower H 128.
Proof.
  intros M H.
  assert (HM : M<=tower H 128).
  { unfold M,BinaryQueryConstruction.resource_bound,H.
    eapply Nat.le_trans with (m:=tower (cubic_height 8 1100 L) 128);[apply tower_monotone;lia|].
    apply tower_height_monotone;unfold cubic_height;nia. }
  split;[exact HM|split].
  - pose proof (SourceReadbackWitnesses.seed_absorption 0 (L+4)) as HR;cbn [tower Nat.add] in HR.
    eapply Nat.le_trans;[exact HR|];eapply Nat.le_trans with (m:=tower (L+4) 128).
    + apply tower_monotone;lia.
    + apply tower_height_monotone;unfold H,cubic_height;cbn [Nat.pow];nia.
  - pose proof (expression_bound seed_expression (cubic_height 8 1100 L) 2 (fun _=>M)
      ltac:(intro;unfold M,BinaryQueryConstruction.resource_bound;reflexivity) ltac:(reflexivity)) as HS.
    change (2*M^2+2<=tower (cubic_height 8 1100 L+9) 5) in HS.
    unfold endpoint_cap;eapply Nat.le_trans;[apply tower_monotone,HS|].
    rewrite <-tower_composition.
    eapply Nat.le_trans;[apply SourceReadbackWitnesses.seed_absorption|].
    eapply Nat.le_trans with (m:=tower ((L+4+3)+(cubic_height 8 1100 L+9)+5) 128).
    + apply tower_monotone;lia.
    + apply tower_height_monotone;unfold H,cubic_height;cbn [Nat.pow];nia.
Qed.

Definition resource_expression:=
  let m:=Input 0 in let k:=Input 1 in let r:=Input 2 in let n:=Input 3 in
  let one:=Constant 1 in let two:=Constant 2 in let three:=Constant 3 in
  let add1 x:=Sum x one in
  let eq:=Sum two (Product (Product two (add1 k)) (Sum k two)) in
  let cast:=Sum (Sum (Product (Constant 5) m) one) eq in
  let sub:=Product (Constant 20) (Power (add1 m) three) in
  let code x:=Product (Product (Constant 16) (add1 (Sum (Sum r n) x))) x in
  let worker:=Product (Product (Constant 128) (Constant 64))
    (Power (Product (Constant 8) (add1 m)) (Constant 8)) in
  let step:=Sum (Sum three k) (Product (Product (Constant 8) (Power (add1 k) (Constant 4))) k) in
  let normalize:=Product (add1 k) (Sum (Constant 4) step) in
  let compare:=Sum (Sum (Constant 5) (Product two normalize)) (Product (add1 (Sum (Sum r n) k)) k) in
  Sum (Sum (Sum (Sum (Sum m (Product three (code m))) (code sub)) (code cast))
    (Product (add1 m) (add1 worker))) (Sum (Sum (Product two m) one) compare).

Theorem resources L n : n<=BinaryQueryConstruction.resource_bound L ->
  charge (L+4) (BinaryQueryConstruction.resource_bound L) n<=resource_bound L.
Proof.
  intro Hn;set (M:=BinaryQueryConstruction.resource_bound L) in *.
  destruct (input_caps L) as [HM [HR HK]];fold M in HM,HK.
  pose proof (expression_bound resource_expression (cubic_height 10 1500 L) 128
    (fun i=>match i with 0=>M|1=>endpoint_cap (L+4) M|2=>L+4|_=>n end)
    ltac:(intros [|[|[|i]]];try assumption;lia) ltac:(reflexivity)) as HE.
  change (charge (L+4) M n<=tower (cubic_height 10 1500 L+3*depth resource_expression)
    (128+depth resource_expression)) in HE.
  eapply Nat.le_trans;[exact HE|].
  clear HE HM HR HK Hn M.
  eapply Nat.le_trans with (m:=tower (cubic_height 10 1500 L+3*64) (128+64)).
  - apply envelope_mono. vm_compute. lia.
  - eapply Nat.le_trans;[apply SourceReadbackWitnesses.seed_absorption|].
    unfold resource_bound;apply tower_height_monotone;unfold cubic_height;lia.
Qed.

Theorem reached_scope c HC t A E p actions x ps : ProofBinaryCodec.decode p=Some c ->
  fst (execute actions (Focus Top (subject (ready_translation c HC t A E))))=Some (x,ps) ->
  let L:=ProofBinaryCodec.bitlength p in let src:=ready_translation c HC t A E in
  exists out y,
    fst (BinaryTransportExecution.execute (endpoint_cap (L+4) (BinaryTransportBounds.code_bound L))
      (map parallel_of_step ps) src)=Some out /\
    fst (locate (position x) (Place ε out))=Some y /\ subject_node y=current ε x /\
    place_checked y /\ context_limit y (L+4) /\ place_rank y<=L+4 /\
    place_full_mass y<=BinaryQueryConstruction.resource_bound L.
Proof.
  intros HD EX L src.
  destruct (BinaryTraversalQueries.binary_reached_query c HC t A E p actions x ps HD EX)
    as [out [y [a [EO [EY [SY [CY REST]]]]]]];fold L src in EO,EY,SY.
  pose proof (BinaryTransportBounds.binary_profile c HC t A E p HD) as HP;fold L src in HP.
  destruct (executed_profile actions _ (Focus Top (subject src)) x ps
    (BinaryTransportBounds.source_profile L) (BinaryTransportBounds.source_profile L) HP EX) as [HL [HN HT]].
  assert (HL' : length (map parallel_of_step ps)<=BinaryTransportBounds.source_profile L) by (rewrite map_length;exact HL).
  destruct (BinaryTransportExecution.binary_execution c HC t A E p (map parallel_of_step ps) (root x) HD HT HL')
    as [out' [EO' [CO [MO [BO WO]]]]];fold L src in EO',BO.
  rewrite EO in EO';injection EO' as <-.
  pose proof (BinaryTransportQueries.binary_output_rank c HC t A E p (map parallel_of_step ps) (root x) out HD HT HL' EO) as RO;fold L in RO.
  pose proof (NormalizedScopeResources.closed_focus out (position x) y (L+4) CO RO EY) as HG.
  pose proof (locate_full_mass _ _ _ EY) as MY.
  pose proof (proj2 (locate_bounds (position x) (Place ε out)) y EY) as [_ RY].
  pose proof (certificate_mass_encoded _ out) as CM.
  pose proof (BinaryTransportQueries.resources L) as BQ;cbn zeta in BQ.
  pose proof (BinaryTraversalQueries.previous_bound L) as BT;pose proof (BinaryQueryConstruction.previous_bound L) as BC.
  exists out,y;split;[exact EO|split;[exact EY|split;[exact SY|split;[exact CY|split;[exact HG|split]]]]].
  - cbn [place_rank context_rank] in RY;lia.
  - cbn [place_full_mass context_mass] in MY;lia.
Qed.

Corollary supplied L p B : length_threshold 10 2000<=L -> 2^(L-1)<=p ->
  tower (p/2) 2<=B -> resource_bound L<=B.
Proof. intros;unfold resource_bound;eapply supplied_tower_bounds with (N:=L) (L:=L) (p:=p);eauto. Qed.
Corollary small L : L<length_threshold 10 2000 ->
  resource_bound L<=tower (cubic_height 10 2000 (length_threshold 10 2000)) 2.
Proof. intros;unfold resource_bound;eapply finite_length_bound with (N:=L) (L:=L);eauto. Qed.
End BinaryGradeQueryBounds.
Print Assumptions BinaryGradeQueryBounds.resources.
Print Assumptions BinaryGradeQueryBounds.reached_scope.
Print Assumptions BinaryGradeQueryBounds.supplied.
Print Assumptions BinaryGradeQueryBounds.small.
