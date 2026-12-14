(** Original-binary-length bounds for the ACTUAL conversion recoder, including
    complete output tree codes. Selecting/constructing its input typing
    structure and coverage of every producer query remain separate obligations. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes CertificatePackets
  CertificateMass CertificateMassEncoding CertificateSerialization CertificateRankBounds CertificateStructureMass
  CertificateRewitnessing CertificateEndpointProfiles CertificateBoundedRewitnessing
  CertificateClassifierErasure CertificateEqualityExecution CertificateEqualityProfiles
  NormalOrderEqualityStep NormalOrderEqualityTrace NormalOrderEqualityComparison
  ExplicitProofChecker ExplicitRuleCodes ExplicitCompilerCache ExplicitCompilerPayloadCache ProofBinaryCodec
  PositiveNormalizationSourceCoverage PositiveNormalizationReductionProfile
  BinaryTransportBounds ElementaryTowerEnvelopes SourceReadbackWitnesses PositiveNormalizationSuppliedTower
  NormalizedCertificateResources.

Module BinaryEqualityExecution.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateMass.CertificateMass CertificateMassEncoding.CertificateMassEncoding
  CertificateRankBounds.CertificateRankBounds CertificateStructureMass.CertificateStructureMass
  CertificateRewitnessing.CertificateRewitnessing CertificateEndpointProfiles.CertificateEndpointProfiles
  CertificateBoundedRewitnessing.CertificateBoundedRewitnessing
  CertificateClassifierErasure.CertificateClassifierErasure
  CertificateEqualityExecution.CertificateEqualityExecution CertificateEqualityProfiles.CertificateEqualityProfiles
  ExplicitCompilerCache.ExplicitCompilerCache ExplicitCompilerPayloadCache.ExplicitCompilerPayloadCache
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  ElementaryTowerEnvelopes.ElementaryTowerEnvelopes PositiveNormalizationSuppliedTower.PositiveNormalizationSuppliedTower.

Definition resource_bound L:=tower (cubic_height 8 400 L) 2.
Definition work_expression :=
  let m:=Input 0 in let k:=Input 1 in let r:=Input 2 in let n:=Input 3 in
  let charge:=Sum (Sum (Constant 3) k)
    (Product (Product (Constant 8) (Power (Sum k (Constant 1)) (Constant 4))) k) in
  let norm:=Product (Sum k (Constant 1)) (Sum (Constant 4) charge) in
  let comp:=Sum (Sum (Constant 5) (Product (Constant 2) norm))
    (Product (Sum (Sum (Sum r (Sum n m)) k) (Constant 1)) k) in
  Product m (Sum (Constant 5) comp).

Theorem resources L M n : M<=BinaryTransportBounds.code_bound L ->
  n<=BinaryTransportBounds.code_bound L ->
  work_cap (L+4) M n<=resource_bound L /\
  16*(L+4+full_cap (L+4) M+1)*full_cap (L+4) M<=resource_bound L.
Proof.
  intros HM Hn;set(s:=BinaryTransportBounds.seed L).
  assert(HS:64<=s)by(unfold s,BinaryTransportBounds.seed;nia).
  pose proof(BinaryTransportBounds.code_tower L)as HC;fold s in HC.
  assert(M0:M<=tower(4*L+80)(s+21))by lia.
  pose proof(expression_bound BinaryTransportBounds.base_expression (4*L+80)(s+21)
    (fun _=>M)ltac:(intro;exact M0)ltac:(change(2<=s+21);lia))as HB.
  change(2*M^2+2<=tower(4*L+80+9)(s+21+3))in HB.
  set(K:=endpoint_cap(L+4)M).
  assert(KB:K<=tower(5*L+96)(s+24)).
  { unfold K,endpoint_cap;eapply Nat.le_trans;[apply tower_monotone;exact HB|].
    rewrite <-tower_composition;replace(L+4+3+(4*L+80+9))with(5*L+96)by lia;
      replace(s+21+3)with(s+24)by lia;reflexivity. }
  assert(Hdom:tower(4*L+80)(s+21)<=tower(5*L+96)(s+24)).
  { eapply Nat.le_trans with(m:=tower(4*L+80)(s+24));
      [apply tower_monotone;lia|apply tower_height_monotone;lia]. }
  assert(MB:M<=tower(5*L+96)(s+24))by lia.
  assert(NB:n<=tower(5*L+96)(s+24))by lia.
  assert(RB:L+4<=tower(5*L+96)(s+24)).
  { change(tower 0(L+4)<=tower(5*L+96)(s+24)).
    eapply Nat.le_trans with(m:=tower 0(s+24));
      [apply tower_monotone;unfold s,BinaryTransportBounds.seed;nia|apply tower_height_monotone;lia]. }
  assert(FIT:tower(5*L+132)(s+36)<=resource_bound L).
  { unfold resource_bound;eapply Nat.le_trans;[apply SourceReadbackWitnesses.seed_absorption|].
    apply tower_height_monotone;unfold s,BinaryTransportBounds.seed,cubic_height;cbn [Nat.pow];nia. }
  split.
  - pose proof(expression_bound work_expression (5*L+96)(s+24)
      (fun i=>match i with 0=>M|1=>K|2=>L+4|_=>n end)
      ltac:(intros[|[|[|i]]];assumption)ltac:(change(8<=s+24);lia))as HW.
    change(work_cap(L+4)M n<=tower(5*L+96+36)(s+24+12))in HW.
    replace(5*L+96+36)with(5*L+132)in HW by lia;
      replace(s+24+12)with(s+36)in HW by lia;eapply Nat.le_trans;eassumption.
  - pose proof(expression_bound BinaryTransportBounds.code_expression (5*L+96)(s+24)
      (fun i=>match i with 0=>M|1=>K|_=>L+4 end)
      ltac:(intros[|[|i]];assumption)ltac:(change(16<=s+24);lia))as HE.
    change(16*((L+4+full_cap(L+4)M+1)*full_cap(L+4)M)<=tower(5*L+96+30)(s+24+10))in HE.
    replace(16*((L+4+full_cap(L+4)M+1)*full_cap(L+4)M))
      with(16*(L+4+full_cap(L+4)M+1)*full_cap(L+4)M)in HE by nia.
    eapply Nat.le_trans;[exact HE|];eapply Nat.le_trans;[|exact FIT].
    eapply Nat.le_trans with(m:=tower(5*L+96+30)(s+36));
      [apply tower_monotone;lia|apply tower_height_monotone;lia].
Qed.

Theorem closed_execution L (p:Certificate 0) : check ε p=true -> certificate_rank p<=L+4 ->
  structure_mass p<=BinaryTransportBounds.code_bound L ->
  exists q, fst(run (endpoint_cap(L+4)(BinaryTransportBounds.code_bound L))p)=Some q /\
    same_typing 0 p q /\ check ε q=true /\
    code_size(encode_certificate q)<=resource_bound L /\
    snd(run (endpoint_cap(L+4)(BinaryTransportBounds.code_bound L))p)<=resource_bound L /\
    PositiveNormalizationSourceCoverage.produce ε q=PositiveNormalizationSourceCoverage.produce ε p.
Proof.
  intros HP HR HM.
  destruct(NormalizedCertificateResources.closed_executed p (L+4)(BinaryTransportBounds.code_bound L)HP HR HM)
    as[q[EQ[SQ[CQ[MQ[RQ[WQ PQ]]]]]]].
  destruct(resources L (BinaryTransportBounds.code_bound L)0 ltac:(lia)ltac:(lia))as[BW BC].
  exists q;split;[exact EQ|split;[exact SQ|split;[exact CQ|split]]].
  - pose proof(certificate_code_cap _ q (L+4)(full_cap(L+4)(BinaryTransportBounds.code_bound L))RQ ltac:(lia))as HC.
    eapply Nat.le_trans;[exact HC|];eapply Nat.le_trans;[|exact BC];apply Nat.mul_le_mono_l,MQ.
  - split;[lia|exact PQ].
Qed.

Theorem binary_reduct_execution c HC t A E p k u : ProofBinaryCodec.decode p=Some c ->
  Steps k (subject(ready_translation c HC t A E)) u ->
  exists Q:CertificateFor ε u (type(ready_translation c HC t A E)), exists q,
    fst(run (endpoint_cap(ProofBinaryCodec.bitlength p+4)
      (BinaryTransportBounds.code_bound(ProofBinaryCodec.bitlength p)))(raw Q))=Some q /\
    same_typing 0 (raw Q) q /\ check ε q=true /\
    code_size(encode_certificate q)<=resource_bound(ProofBinaryCodec.bitlength p) /\
    snd(run (endpoint_cap(ProofBinaryCodec.bitlength p+4)
      (BinaryTransportBounds.code_bound(ProofBinaryCodec.bitlength p)))(raw Q))<=resource_bound(ProofBinaryCodec.bitlength p) /\
    PositiveNormalizationSourceCoverage.produce ε q=PositiveNormalizationSourceCoverage.produce ε (raw Q).
Proof.
  intros HD HS.
  destruct(BinaryTransportBounds.binary_reduct_code c HC t A E p k u HD HS)as[Q[RQ[MQ CQ]]].
  exists Q;apply closed_execution;[exact(proj1(raw_checked Q))|exact RQ|].
  pose proof(full_mass _ (raw Q))as SQ.
  assert(HF:BinaryTransportBounds.complete_mass(ProofBinaryCodec.bitlength p)<=
    BinaryTransportBounds.code_bound(ProofBinaryCodec.bitlength p)).
  { unfold BinaryTransportBounds.code_bound;nia. }
  lia.
Qed.

Corollary supplied L p B : length_threshold 8 400<=L -> 2^(L-1)<=p ->
  tower(p/2)2<=B -> resource_bound L<=B.
Proof. intros HL Hp HB;unfold resource_bound;eapply supplied_tower_bounds with(N:=L)(L:=L)(p:=p);eauto. Qed.
Corollary small L : L<length_threshold 8 400 ->
  resource_bound L<=tower(cubic_height 8 400(length_threshold 8 400))2.
Proof. intro HL;unfold resource_bound;eapply finite_length_bound with(N:=L)(L:=L);eauto. Qed.

End BinaryEqualityExecution.
Print Assumptions BinaryEqualityExecution.resources.
Print Assumptions BinaryEqualityExecution.closed_execution.
Print Assumptions BinaryEqualityExecution.binary_reduct_execution.
Print Assumptions BinaryEqualityExecution.supplied.
Print Assumptions BinaryEqualityExecution.small.
