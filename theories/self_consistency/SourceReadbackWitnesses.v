(** Complete readback-comparison witnesses for the original explicit source.
    Compression is performed on the ORIGINAL rank support. The complete
    pullback lists, their counters and normalization certificates have
    original-source bounds. No readback fuel premise is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime Rank SortBounds.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateMass CertificateMassEncoding
  ExplicitJudgments ExplicitRuleCodes ExplicitProofChecker ExplicitSourceSize
  ExplicitSourceCompression ExplicitCompressedSize ExplicitCompressedCompiler ExplicitSourceRanks
  SortRenaming RankCompression ProofBinaryCodec
  CertificateEqualityOperations CertificateConversionBounds CertificateParallelSpans ExplicitConversionBounds
  PositiveNormalizationCertificates PositiveNormalizationReadback PositiveNormalizationCertificateHeight
  NormalizedTypeJudgments NormalizedSourcePackets NormalizedSourceCoverage
  NormalizedSyntaxBounds NormalizedBinaryInitialization NormalizedSourceProfile
  NormalizedReadbackResources ReadbackSpanCoherence
  StandardReductionPrograms StandardPullbackTrace StandardReadback
  ElementaryTowerEnvelopes PositiveNormalizationSuppliedTower.

Module SourceReadbackWitnesses.
Import RankEstimate CertificateMass.CertificateMass CertificateMassEncoding.CertificateMassEncoding
  ExplicitRuleCodes.ExplicitRuleCodes ExplicitProofChecker.ExplicitProofChecker ExplicitSourceSize.ExplicitSourceSize
  ExplicitSourceCompression.ExplicitSourceCompression ExplicitCompressedSize.ExplicitCompressedSize
  ExplicitCompressedCompiler.ExplicitCompressedCompiler
  CertificateEqualityOperations.CertificateEqualityOperations CertificateConversionBounds.CertificateConversionBounds
  CertificateParallelSpans.CertificateParallelSpans ExplicitConversionBounds.ExplicitConversionBounds
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationCertificateHeight.PositiveNormalizationCertificateHeight
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedSourcePackets.NormalizedSourcePackets
  NormalizedSourceCoverage.NormalizedSourceCoverage NormalizedSyntaxBounds.NormalizedSyntaxBounds
  NormalizedSourceProfile.NormalizedSourceProfile NormalizedReadbackResources.NormalizedReadbackResources
  ReadbackSpanCoherence.ReadbackSpanCoherence
  StandardReductionPrograms.StandardReductionPrograms StandardPullbackTrace.StandardPullbackTrace
  StandardReadback.StandardReadback.

Lemma equality_fields n G t u A (d : @ExplicitJudgments.ExplicitJudgments.equal n G t u A) :
  1+context_mass G+nodes t+nodes u+nodes A<=equality_size d.
Proof.
  destruct d; cbn [equality_size]; unfold local_mass;
    cbn [judgment_mass conclusion nodes]; lia.
Qed.

Definition seed L:=4*(L+1)^2+5.
Definition comparison_bound L:=tower (3*L+58) (seed L+19).
Definition certificate_bound L:=8^(3*(S (source_budget L)*S (source_budget L)+source_budget L)+2).

Definition certificate_expression :=
  let x:=ElementaryTowerEnvelopes.Input 0 in
  let y:=ElementaryTowerEnvelopes.Sum x (ElementaryTowerEnvelopes.Constant 1) in
  ElementaryTowerEnvelopes.Power (ElementaryTowerEnvelopes.Constant 8)
    (ElementaryTowerEnvelopes.Sum
      (ElementaryTowerEnvelopes.Product (ElementaryTowerEnvelopes.Constant 3)
        (ElementaryTowerEnvelopes.Sum (ElementaryTowerEnvelopes.Product y y) x))
      (ElementaryTowerEnvelopes.Constant 2)).

Lemma certificate_tower L : certificate_bound L<=tower (2*L+19) (2*L+14).
Proof.
  pose proof (ElementaryTowerEnvelopes.expression_bound certificate_expression
    (S (2*L)) (2*L+8) (fun _=>source_budget L)) as H.
  specialize (H ltac:(intro; unfold source_budget; apply tower_monotone; lia)
    ltac:(change (8<=2*L+8); lia)).
  change (8^(3*((source_budget L+1)*(source_budget L+1)+source_budget L)+2)<=
    tower (S (2*L)+18) (2*L+8+6)) in H.
  rewrite !Nat.add_1_r in H.
  replace (S (2*L)+18) with (2*L+19) in H by lia;
    replace (2*L+8+6) with (2*L+14) in H by lia; exact H.
Qed.

Lemma seed_absorption h s : tower h s<=tower (h+s) 2.
Proof.
  assert (HE : forall n,S n<=2^n) by (intro n; induction n; cbn [Nat.pow]; nia).
  assert (HB : forall n,n+2<=tower n 2).
  { intro n; induction n; cbn [tower]; [lia|pose proof (HE (tower n 2)); lia]. }
  rewrite tower_composition; apply tower_monotone; pose proof (HB s); lia.
Qed.

Theorem source_bounds_fit L :
  comparison_bound L<=tower (PositiveNormalizationSuppliedTower.cubic_height 8 100 L) 2 /\
  certificate_bound L<=tower (PositiveNormalizationSuppliedTower.cubic_height 8 100 L) 2.
Proof.
  split.
  - unfold comparison_bound; eapply Nat.le_trans; [apply seed_absorption|].
    apply tower_height_monotone; unfold seed,PositiveNormalizationSuppliedTower.cubic_height; cbn [Nat.pow]; nia.
  - eapply Nat.le_trans; [apply certificate_tower|].
    eapply Nat.le_trans; [apply seed_absorption|].
    apply tower_height_monotone; unfold PositiveNormalizationSuppliedTower.cubic_height; cbn [Nat.pow]; nia.
Qed.

Corollary source_bounds_supplied L p B :
  PositiveNormalizationSuppliedTower.length_threshold 8 100<=L ->
  2^(L-1)<=p -> tower (p/2) 2<=B -> comparison_bound L<=B /\ certificate_bound L<=B.
Proof.
  intros HL Hp HB; destruct (source_bounds_fit L) as [HC HD]; split;
    eapply PositiveNormalizationSuppliedTower.supplied_tower_bounds with (a:=8) (b:=100) (N:=L) (L:=L) (p:=p);
    eauto.
Qed.

Corollary source_bounds_small L : L<PositiveNormalizationSuppliedTower.length_threshold 8 100 ->
  let B:=tower (PositiveNormalizationSuppliedTower.cubic_height 8 100
    (PositiveNormalizationSuppliedTower.length_threshold 8 100)) 2 in
  comparison_bound L<=B /\ certificate_bound L<=B.
Proof.
  intros HL B; destruct (source_bounds_fit L) as [HC HD]; split; unfold B;
    eapply PositiveNormalizationSuppliedTower.finite_length_bound with (N:=L) (L:=L); eauto.
Qed.

Lemma field_encoding n (G : Ctx nat n) (t : Term nat n) L :
  context_mass G+nodes t<=L -> maxRankLiteral t<=L -> encodingSize t<=seed L.
Proof.
  intros HM HT; pose proof (context_scope_mass _ G) as Hn.
  pose proof (encoding_nodes _ t L HT) as HE; unfold seed; cbn [Nat.pow]; nia.
Qed.

Definition Comparison {n} (t u : Term nat n) L :=
  exists dt du N v pt pu ts us jt ju,
    checkN t dt=true /\ checkN u du=true /\ readN t dt=Some N /\ readN u du=Some N /\
    execute pt t=Some v /\ execute pu u=Some v /\
    check_trace t v ts=true /\ check_trace u v us=true /\
    NormalPath jt v N /\ NormalPath ju v N /\ length ts=S jt /\ length us=S ju /\
    jt<=source_budget L /\ ju<=source_budget L /\ nodes N<=source_budget L /\
    Forall (fun p=>steps p+1<=comparison_bound L) ts /\
    Forall (fun p=>steps p+1<=comparison_bound L) us /\
    code_size (encode_trace ts)<=comparison_bound L /\
    code_size (encode_trace us)<=comparison_bound L /\
    PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds.normal_size dt<=certificate_bound L /\
    PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds.normal_size du<=certificate_bound L.

Theorem source_comparison n (G : Ctx nat n) t u A
  (d : ExplicitJudgments.ExplicitJudgments.equal G t u A) L :
  equality_size d<=L -> ContextLiterals G L -> maxRankLiteral t<=L -> maxRankLiteral u<=L ->
  Comparison t u L.
Proof.
  intros HL HG HT HU; pose proof (equality_fields _ _ _ _ _ d) as HF.
  destruct (proj2 (proj2 source_coverage) _ _ _ _ _ d) as [D [[HD] [[Qt] [Qu]]]].
  destruct (packet_normalized _ _ _ _ Qt) as [N [dt [CT [RT HNt]]]],
    (packet_normalized _ _ _ _ Qu) as [M [du [CU [RU HNu]]]].
  pose proof (source_coherent _ _ _ _ _ d _ _ _ _ RT RU) as EN; subst M.
  pose proof (source_field_support _ _ _ HD _ _ (packet_typing Qt) L HG HT ltac:(lia)) as HSt.
  pose proof (source_field_support _ _ _ HD _ _ (packet_typing Qu) L HG HU ltac:(lia)) as HSu.
  destruct (source_span _ _ _ _ _ d) as [v [Pt Pu]].
  pose proof (compilation_rounds _ _ _ _ _ d) as HK.
  assert (Htseed : 2*nodes t+2<=seed L) by (unfold seed; cbn [Nat.pow]; nia).
  assert (Huseed : 2*nodes u+2<=seed L) by (unfold seed; cbn [Nat.pow]; nia).
  assert (Hkseed : rounds (compile_equality d)<=seed L) by (unfold seed; cbn [Nat.pow]; nia).
  assert (Hseed : 5<=seed L) by (unfold seed; lia).
  destruct (supported_transport_trace _ _ _ _ (packet_typing Qt) (2*L) _ _ _ _ (seed L)
    HSt Pt RT (field_encoding _ G t L ltac:(lia) HT) Htseed Hkseed Hseed)
    as [jt [s [pt [ts [Hvt [Hts [Ept [Ets [Lts [Hjt [Bts [Cts Cpt]]]]]]]]]]]].
  destruct (supported_transport_trace _ _ _ _ (packet_typing Qu) (2*L) _ _ _ _ (seed L)
    HSu Pu RU (field_encoding _ G u L ltac:(lia) HU) Huseed Hkseed Hseed)
    as [ju [z [pu [us [Hvu [Hus [Epu [Eus [Lus [Hju [Bus [Cus Cpu]]]]]]]]]]]].
  assert (HB : tower (S (2*L)+rounds (compile_equality d)+57) (seed L+19)<=comparison_bound L).
  { unfold comparison_bound; apply tower_height_monotone; lia. }
  assert (HEt : expansions dt<=source_budget L).
  { eapply Nat.le_trans; [exact (proj1 (readback_profile _ _ _ _ (packet_typing Qt) _ _ _ HSt RT))|].
    unfold source_budget; apply tower_monotone; lia. }
  assert (HEu : expansions du<=source_budget L).
  { eapply Nat.le_trans; [exact (proj1 (readback_profile _ _ _ _ (packet_typing Qu) _ _ _ HSu RU))|].
    unfold source_budget; apply tower_monotone; lia. }
  assert (HN : nodes N<=source_budget L) by
    exact (source_field_readback _ _ _ HD _ _ (packet_typing Qt) L _ _ HG HT ltac:(lia) RT).
  exists dt,du,N,v,pt,pu,ts,us,jt,ju.
  split; [exact CT|]; split; [exact CU|]; split; [exact RT|]; split; [exact RU|].
  split; [exact Ept|]; split; [exact Epu|]; split; [exact Ets|]; split; [exact Eus|].
  split; [exact Hvt|]; split; [exact Hvu|]; split; [exact Lts|]; split; [exact Lus|].
  split; [lia|]; split; [lia|]; split; [exact HN|]; split.
  - eapply Forall_impl with
      (P:=fun p=>steps p+1<=tower (S (2*L)+rounds (compile_equality d)+57) (seed L+19));
      [|exact Bts]; intros p Hp; lia.
  - split.
    + eapply Forall_impl with
        (P:=fun p=>steps p+1<=tower (S (2*L)+rounds (compile_equality d)+57) (seed L+19));
        [|exact Bus]; intros p Hp; lia.
    + split; [lia|]; split; [lia|]; split; unfold certificate_bound.
      * apply accepted_normal_profile_bound with (t:=t); [exact CT|].
        exact (source_field_profile _ _ _ HD _ _ (packet_typing Qt) L HG HT ltac:(lia)).
      * apply accepted_normal_profile_bound with (t:=u); [exact CU|].
        exact (source_field_profile _ _ _ HD _ _ (packet_typing Qu) L HG HU ltac:(lia)).
Qed.

Corollary compressed_comparison n (G : Ctx nat n) t u A
  (d : ExplicitJudgments.ExplicitJudgments.equal G t u A) L :
  code_size (quote_equality d)<=L ->
  let rho:=compress (equality_support d) in Comparison (relabel rho t) (relabel rho u) L.
Proof.
  intros HL rho.
  assert (HR : forall a,rho a<=L).
  { intro a; unfold rho; pose proof (compress_bound (equality_support d) a).
    pose proof (proj2 (proj2 support_quoted_bound) _ _ _ _ _ d); lia. }
  eapply source_comparison with
    (d:=map_equal (equality_support d) d (incl_refl _)).
  - rewrite (proj2 (proj2 compressed_size)).
    pose proof (proj2 (proj2 quoted_size) _ _ _ _ _ d); lia.
  - apply NormalizedBinaryInitialization.relabeled_context_literals,HR.
  - apply ExplicitSourceRanks.relabel_literal_bound,HR.
  - apply ExplicitSourceRanks.relabel_literal_bound,HR.
Qed.

Corollary binary_comparison n (G : Ctx nat n) t u A
  (d : ExplicitJudgments.ExplicitJudgments.equal G t u A) :
  let L:=ProofBinaryCodec.bitlength (ProofBinaryCodec.encode (quote_equality d)) in
  let rho:=compress (equality_support d) in Comparison (relabel rho t) (relabel rho u) L.
Proof.
  cbn zeta; apply compressed_comparison.
  pose proof (ProofBinaryCodec.encoded_size (quote_equality d)); lia.
Qed.

End SourceReadbackWitnesses.
Print Assumptions SourceReadbackWitnesses.equality_fields.
Print Assumptions SourceReadbackWitnesses.field_encoding.
Print Assumptions SourceReadbackWitnesses.certificate_tower.
Print Assumptions SourceReadbackWitnesses.seed_absorption.
Print Assumptions SourceReadbackWitnesses.source_bounds_fit.
Print Assumptions SourceReadbackWitnesses.source_bounds_supplied.
Print Assumptions SourceReadbackWitnesses.source_bounds_small.
Print Assumptions SourceReadbackWitnesses.source_comparison.
Print Assumptions SourceReadbackWitnesses.compressed_comparison.
Print Assumptions SourceReadbackWitnesses.binary_comparison.
