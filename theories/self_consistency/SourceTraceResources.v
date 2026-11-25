(** Full serialized checking work for the source comparison witnesses.
    Bounds include every program, normal step, literal/index comparison and
    decoder operation. They refer to original binary source length, not the
    size of a compiled or normalized auxiliary proof. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime Rank SortBounds.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateMass
  ExplicitJudgments ExplicitRuleCodes ExplicitProofChecker ExplicitSourceSize
  ExplicitSourceCompression ExplicitCompressedSize ExplicitSourceRanks
  SortRenaming RankCompression ProofBinaryCodec
  PositiveNormalizationCertificates PositiveNormalizationReadback
  NormalizedSyntaxBounds NormalizedBinaryInitialization
  StandardReductionPrograms StandardPullbackTrace StandardTraceChecking
  SourceReadbackWitnesses PositiveNormalizationSuppliedTower.

Module SourceTraceResources.
Import RankEstimate CertificateMass.CertificateMass
  ExplicitRuleCodes.ExplicitRuleCodes ExplicitProofChecker.ExplicitProofChecker ExplicitSourceSize.ExplicitSourceSize
  ExplicitSourceCompression.ExplicitSourceCompression ExplicitCompressedSize.ExplicitCompressedSize
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback NormalizedSyntaxBounds.NormalizedSyntaxBounds
  StandardReductionPrograms.StandardReductionPrograms StandardPullbackTrace.StandardPullbackTrace
  StandardTraceChecking.StandardTraceChecking SourceReadbackWitnesses.SourceReadbackWitnesses
  PositiveNormalizationSuppliedTower.PositiveNormalizationSuppliedTower.

Definition work_bound L:=tower (cubic_height 8 220 L) 2.

Theorem comparison_work ps n (t u : Term nat n) L : check_trace t u ps=true ->
  Forall (fun p=>steps p+1<=comparison_bound L) ps -> encodingSize t<=seed L ->
  code_size (encode_trace ps)<=comparison_bound L ->
  snd (serialized_run t u (encode_trace ps))<=work_bound L.
Proof.
  intros HC HF HT Hcode.
  assert (HB : comparison_bound L<=tower (3*L+58) (seed L+24)).
  { unfold comparison_bound; apply tower_monotone; lia. }
  assert (HS : seed L<=tower (3*L+58) (seed L+24)).
  { change (tower 0 (seed L)<=tower (3*L+58) (seed L+24)).
    eapply Nat.le_trans with (m:=tower 0 (seed L+24));
      [apply tower_monotone; lia|apply tower_height_monotone; lia]. }
  assert (HF' : Forall (fun p=>steps p<=tower (3*L+58) (seed L+24)) ps).
  { eapply Forall_impl with (P:=fun p=>steps p+1<=comparison_bound L); [|exact HF]; intros p Hp; lia. }
  pose proof (unary_serialized_tower ps _ t u (3*L+58) (seed L+24)
    HC HF' ltac:(lia) ltac:(lia) ltac:(lia)) as H.
  eapply Nat.le_trans; [exact H|]; unfold work_bound.
  eapply Nat.le_trans; [apply seed_absorption|].
  apply tower_height_monotone; unfold cubic_height,seed; cbn [Nat.pow]; nia.
Qed.

Definition WorkingComparison {n} (t u : Term nat n) L :=
  exists dt du N v ts us,
    checkN t dt=true /\ checkN u du=true /\ readN t dt=Some N /\ readN u du=Some N /\
    fst (serialized_run t v (encode_trace ts))=true /\
    fst (serialized_run u v (encode_trace us))=true /\
    snd (serialized_run t v (encode_trace ts))<=work_bound L /\
    snd (serialized_run u v (encode_trace us))<=work_bound L /\
    code_size (encode_trace ts)<=comparison_bound L /\
    code_size (encode_trace us)<=comparison_bound L /\
    PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds.normal_size dt<=certificate_bound L /\
    PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds.normal_size du<=certificate_bound L.

Theorem source_work n (G : Ctx nat n) t u A
  (d : ExplicitJudgments.ExplicitJudgments.equal G t u A) L :
  equality_size d<=L -> ContextLiterals G L -> maxRankLiteral t<=L -> maxRankLiteral u<=L ->
  WorkingComparison t u L.
Proof.
  intros HL HG Ht Hu; pose proof (equality_fields _ _ _ _ _ d) as HF.
  destruct (source_comparison _ _ _ _ _ d L HL HG Ht Hu)
    as [dt [du [N [v [pt [pu [ts [us [jt [ju
      [CT [CU [RT [RU [Ept [Epu [Ets [Eus [Hvt [Hvu [Lts [Lus [Hjt [Hju [HN
      [Bts [Bus [Cts [Cus [Cdt Cdu]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  exists dt,du,N,v,ts,us.
  split; [exact CT|]; split; [exact CU|]; split; [exact RT|]; split; [exact RU|].
  split; [rewrite encoded_correct; exact Ets|]; split; [rewrite encoded_correct; exact Eus|]; split.
  - apply comparison_work; try assumption; exact (field_encoding _ G t L ltac:(lia) Ht).
  - split.
    + apply comparison_work; try assumption; exact (field_encoding _ G u L ltac:(lia) Hu).
    + repeat split; assumption.
Qed.

Corollary compressed_work n (G : Ctx nat n) t u A
  (d : ExplicitJudgments.ExplicitJudgments.equal G t u A) L :
  code_size (quote_equality d)<=L ->
  let rho:=compress (equality_support d) in WorkingComparison (relabel rho t) (relabel rho u) L.
Proof.
  intros HL rho.
  assert (HR : forall a,rho a<=L).
  { intro a; unfold rho; pose proof (compress_bound (equality_support d) a).
    pose proof (proj2 (proj2 support_quoted_bound) _ _ _ _ _ d); lia. }
  eapply source_work with (d:=map_equal (equality_support d) d (incl_refl _)).
  - rewrite (proj2 (proj2 compressed_size)); pose proof (proj2 (proj2 quoted_size) _ _ _ _ _ d); lia.
  - apply NormalizedBinaryInitialization.relabeled_context_literals,HR.
  - apply ExplicitSourceRanks.relabel_literal_bound,HR.
  - apply ExplicitSourceRanks.relabel_literal_bound,HR.
Qed.

Corollary binary_work n (G : Ctx nat n) t u A
  (d : ExplicitJudgments.ExplicitJudgments.equal G t u A) :
  let L:=ProofBinaryCodec.bitlength (ProofBinaryCodec.encode (quote_equality d)) in
  let rho:=compress (equality_support d) in WorkingComparison (relabel rho t) (relabel rho u) L.
Proof.
  cbn zeta; apply compressed_work; pose proof (ProofBinaryCodec.encoded_size (quote_equality d)); lia.
Qed.

Corollary work_supplied L p B : length_threshold 8 220<=L ->
  2^(L-1)<=p -> tower (p/2) 2<=B -> work_bound L<=B.
Proof.
  intros HL Hp HB; unfold work_bound; eapply supplied_tower_bounds with (N:=L) (L:=L) (p:=p); eauto.
Qed.

Corollary work_small L : L<length_threshold 8 220 ->
  work_bound L<=tower (cubic_height 8 220 (length_threshold 8 220)) 2.
Proof.
  intro HL; unfold work_bound; eapply finite_length_bound with (N:=L) (L:=L); eauto.
Qed.

End SourceTraceResources.
Print Assumptions SourceTraceResources.comparison_work.
Print Assumptions SourceTraceResources.source_work.
Print Assumptions SourceTraceResources.compressed_work.
Print Assumptions SourceTraceResources.binary_work.
Print Assumptions SourceTraceResources.work_supplied.
Print Assumptions SourceTraceResources.work_small.
