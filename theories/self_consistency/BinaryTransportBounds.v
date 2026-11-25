(** Complete ORIGINAL certificate codes for every counted reduct of the
    actual binary-source compiler. Typing structure and equality witnesses
    have separate bounds. This is native bounded existence, not a construction
    runtime estimate or an internal EA deduction. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Preservation Ranks.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime Rank.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  CertificatePackets CertificateMass CertificateMassEncoding CertificateSerialization
  CertificateRankBounds CertificateClassifierGrades CertificateSpanBudget CertificateSpanPackets
  CertificateHereditaryCache CertificatePayloadCache CertificateCacheCorrectness CertificateCacheGrades
  CertificateStructureMass CertificateStructureRanks CertificateStructurePaths
  CertificateEndpointProfiles CertificateProfileEquality CertificateRewitnessing CertificateBoundedRewitnessing
  PositiveNormalizationReductionProfile CertificateNativeSafety
  ExplicitCompressedCompiler ExplicitCompilerCache ExplicitCompilerPayloadCache
  ExplicitCompilerRanks ExplicitSourceRanks ExplicitSourceCompression
  ExplicitProofChecker ExplicitRuleCodes ProofBinaryCodec
  ElementaryTowerEnvelopes PositiveNormalizationSuppliedTower SourceReadbackWitnesses
  NormalizedCertificateAllowance NormalizedCertificateResources.

Module BinaryTransportBounds.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateMass.CertificateMass CertificateMassEncoding.CertificateMassEncoding
  CertificateRankBounds.CertificateRankBounds CertificateClassifierGrades.CertificateClassifierGrades
  CertificateSpanBudget.CertificateSpanBudget CertificateSpanPackets.CertificateSpanPackets
  CertificateHereditaryCache.CertificateHereditaryCache CertificatePayloadCache.CertificatePayloadCache
  CertificateCacheCorrectness.CertificateCacheCorrectness CertificateStructureMass.CertificateStructureMass
  CertificateStructureRanks.CertificateStructureRanks CertificateStructurePaths.CertificateStructurePaths
  CertificateEndpointProfiles.CertificateEndpointProfiles CertificateProfileEquality.CertificateProfileEquality
  CertificateRewitnessing.CertificateRewitnessing CertificateBoundedRewitnessing.CertificateBoundedRewitnessing
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  ExplicitCompressedCompiler.ExplicitCompressedCompiler ExplicitCompilerCache.ExplicitCompilerCache
  ExplicitCompilerPayloadCache.ExplicitCompilerPayloadCache
  ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.

Definition source_profile L := tower (L+5) (8*(L+1)^2+2).
Definition cache_mass L := tower (3*L+10) (18*L*L+25*L+98).
Definition initial_mass L := 2^(source_profile L)+cache_mass L+64.
Definition transported_mass L := path_mass (source_profile L) (source_profile L) (initial_mass L).
Definition complete_mass L := full_cap (L+4) (transported_mass L).
Definition code_bound L := 16*(L+4+complete_mass L+1)*complete_mass L.
Definition seed L := 18*L*L+25*L+128.

Section Closed.
Variable c : code.
Variable HC : ExplicitProofChecker.ExplicitProofChecker.check c=true.
Variables t A : Term nat 0.
Variable E : ExplicitProofChecker.ExplicitProofChecker.claim c=
  ExplicitRuleCodes.ExplicitRuleCodes.encode_judgment
    (ExplicitRuleCodes.ExplicitRuleCodes.TypingJudgment ε t A).
Let q := ready_translation c HC t A E.

Lemma ready_checked : check ε q=true.
Proof. exact (proj1 (ready_translation_checked c HC t A E)). Qed.

Lemma binary_literal p : ProofBinaryCodec.decode p=Some c ->
  certificate_rank q<=ProofBinaryCodec.bitlength p+3.
Proof.
  intro HD; set (L:=ProofBinaryCodec.bitlength p).
  assert (HR : certificate_rank (translation c HC 0 ε t A E)<=S L).
  { unfold translation; apply ExplicitCompilerRanks.compiled_rank_bound.
    unfold ExplicitSourceCompression.compress_typing.
    apply (proj1 (proj2 ExplicitSourceRanks.compressed_literals)).
    intro r; pose proof (original_rank_support c HC 0 ε t A E r) as HR.
    pose proof (proj1 (ProofBinaryCodec.decoded_size p c HD)); unfold source_rho in HR; lia. }
  unfold q,ready_translation,cached_translation.
  change (certificate_rank (initialize (translation c HC 0 ε t A E) ε empty_environment)<=L+3).
  replace (L+3) with (S L+2) by lia.
  apply CertificateCacheGrades.initialized_rank; [cbn;lia|exact HR|intro i;inversion i].
Qed.

Theorem binary_profile p : ProofBinaryCodec.decode p=Some c ->
  Profile (subject q) (source_profile (ProofBinaryCodec.bitlength p))
    (source_profile (ProofBinaryCodec.bitlength p)).
Proof.
  intro HD; set (L:=ProofBinaryCodec.bitlength p).
  pose proof (binary_literal p HD) as HR; fold L in HR.
  pose proof (binary_subject_bound c HC 0 ε t A E p HD) as HN; fold L in HN.
  pose proof (proj1 (proj2 (ready_translation_checked c HC t A E))) as EQ.
  change (subject q=subject (translation c HC 0 ε t A E)) in EQ.
  pose proof (nodes_encoding (subject q)) as Hnodes; rewrite EQ in Hnodes.
  pose proof (proj1 (NormalizedCertificateAllowance.closed_profiles q (L+4)
    ready_checked ltac:(lia))) as HP.
  assert (HB : tower (S (L+4)) (2*nodes (subject q)+2)<=source_profile L).
  { unfold source_profile; replace (S (L+4)) with (L+5) by lia.
    apply tower_monotone; rewrite EQ; rewrite Nat.add_1_r; nia. }
  eapply profile_mono; [exact HB|exact HB|exact HP].
Qed.

Theorem binary_reduct_code p k u : ProofBinaryCodec.decode p=Some c -> Steps k (subject q) u ->
  exists Q : CertificateFor ε u (type q),
    certificate_rank (raw Q)<=ProofBinaryCodec.bitlength p+4 /\
    certificate_mass (raw Q)<=complete_mass (ProofBinaryCodec.bitlength p) /\
    code_size (encode_certificate (raw Q))<=code_bound (ProofBinaryCodec.bitlength p).
Proof.
  intros HD HS; set (L:=ProofBinaryCodec.bitlength p).
  pose proof (binary_literal p HD) as HR; fold L in HR.
  pose proof (binary_profile p HD) as HP; fold L in HP.
  pose proof (binary_ready_mass p c HC t A E HD) as HM; fold q L in HM.
  change (certificate_mass q<=cache_mass L) in HM.
  pose proof (full_mass _ q) as HTM; pose proof (allowance_bound _ q) as HTR.
  pose (P := ({| raw:=q;raw_checked:=conj ready_checked (conj eq_refl eq_refl) |}
    : CertificateFor ε (subject q) (type q))).
  destruct (ranked_counted_path _ _ _ _ HS ε (type q) P empty_environment
    (raw_budget q) (initial_mass L) (source_profile L) (source_profile L) (L+4)
    ltac:(intro i;inversion i) (proj1 (translation_ready c HC t A E))
    (checked_supported _ q ε ready_checked)
    ltac:(change (structure_mass q<=initial_mass L);unfold initial_mass;lia)
    ltac:(cbn [context_mass];lia) HP ltac:(unfold initial_mass;lia)
    ltac:(cbn;lia) ltac:(change (transport_rank q<=L+4);lia)) as [R' [U [JU [CU [RU [BR MU]]]]]].
  pose proof (proj1 (HP _ _ HS)) as HK.
  assert (BM : structure_mass (raw U)<=transported_mass L).
  { eapply Nat.le_trans; [exact MU|].
    unfold transported_mass,path_mass; apply Nat.pow_le_mono_r.
    - unfold initial_mass;lia.
    - apply Nat.pow_le_mono_r; [pose proof (exponent_positive (source_profile L));lia|exact HK]. }
  destruct (NormalizedCertificateResources.closed_executed (raw U) (L+4) (transported_mass L)
    (proj1 (raw_checked U)) ltac:(pose proof (literal_bound _ (raw U));lia) BM)
    as [v [EO [SV [CV [MV [RV [WV EV]]]]]]].
  assert (FV : matches v u (type q)).
  { destruct (fields _ _ _ SV) as [ES ET]; unfold matches;
      rewrite ES,ET; exact (proj2 (raw_checked U)). }
  exists {|raw:=v;raw_checked:=conj CV FV|}; cbn [raw]; split; [exact RV|split; [exact MV|]].
  unfold code_bound; fold (complete_mass L) in MV.
  eapply Nat.le_trans; [apply certificate_code_cap with (R:=L+4) (K:=complete_mass L); try lia|].
  apply Nat.mul_le_mono_l; exact MV.
Qed.
End Closed.

Definition initial_expression := Sum (Sum (Power (Constant 2) (Input 0)) (Input 1)) (Constant 64).
Definition base_expression := Sum (Product (Constant 2) (Power (Input 0) (Constant 2))) (Constant 2).
Definition code_expression :=
  let m:=Input 0 in let k:=Input 1 in let r:=Input 2 in
  let f:=Product m (Sum (Sum (Constant 2)
    (Product (Product (Constant 2) (Sum k (Constant 1))) (Sum k (Constant 2)))) (Constant 1)) in
  Product (Constant 16) (Product (Sum (Sum r f) (Constant 1)) f).

Theorem code_tower L : code_bound L<=tower (4*L+80) (seed L+21).
Proof.
  assert (Hseed : 64<=seed L) by (unfold seed;nia).
  assert (HP : source_profile L<=tower (3*L+10) (seed L)).
  { unfold source_profile; eapply Nat.le_trans with (m:=tower (L+5) (seed L)).
    - apply tower_monotone; unfold seed; cbn [Nat.pow]; nia.
    - apply tower_height_monotone;lia. }
  assert (HM : cache_mass L<=tower (3*L+10) (seed L)).
  { unfold cache_mass;apply tower_monotone;unfold seed;lia. }
  pose proof (expression_bound initial_expression (3*L+10) (seed L)
    (fun i=>match i with 0=>source_profile L|_=>cache_mass L end)
    ltac:(intros [|i];assumption) ltac:(exact Hseed)) as HI.
  change (initial_mass L<=tower (3*L+10+9) (seed L+3)) in HI.
  assert (HP' : source_profile L<=tower (3*L+19) (seed L+3)).
  { eapply Nat.le_trans; [exact HP|].
    eapply Nat.le_trans with (m:=tower (3*L+10) (seed L+3)); [apply tower_monotone;lia|].
    apply tower_height_monotone;lia. }
  pose proof (path_mass_tower (source_profile L) (source_profile L) (initial_mass L)
    (3*L+19) (seed L+3) ltac:(lia) HP' HP' ltac:(replace (3*L+19) with (3*L+10+9) by lia;exact HI)) as HT.
  change (transported_mass L<=tower (3*L+19+15) (seed L+3+5)) in HT.
  pose proof (expression_bound base_expression (3*L+34) (seed L+8)
    (fun _=>transported_mass L) ltac:(intro;replace (3*L+34) with (3*L+19+15) by lia;
      replace (seed L+8) with (seed L+3+5) by lia;exact HT) ltac:(cbn [base_expression constants];lia)) as HB.
  change (2*transported_mass L^2+2<=tower (3*L+34+9) (seed L+8+3)) in HB.
  assert (HE : endpoint_cap (L+4) (transported_mass L)<=tower (4*L+50) (seed L+11)).
  { unfold endpoint_cap; eapply Nat.le_trans; [apply tower_monotone;exact HB|].
    rewrite <-tower_composition;replace (L+4+3+(3*L+34+9)) with (4*L+50) by lia;
      replace (seed L+8+3) with (seed L+11) by lia;reflexivity. }
  assert (HT' : transported_mass L<=tower (4*L+50) (seed L+11)).
  { eapply Nat.le_trans; [exact HT|].
    eapply Nat.le_trans with (m:=tower (3*L+19+15) (seed L+11)); [apply tower_monotone;lia|].
    apply tower_height_monotone;lia. }
  assert (HR : L+4<=tower (4*L+50) (seed L+11)).
  { change (tower 0 (L+4)<=tower (4*L+50) (seed L+11)).
    eapply Nat.le_trans with (m:=tower 0 (seed L+11));
      [apply tower_monotone;unfold seed;nia|apply tower_height_monotone;lia]. }
  pose proof (expression_bound code_expression (4*L+50) (seed L+11)
    (fun i=>match i with 0=>transported_mass L|1=>endpoint_cap (L+4) (transported_mass L)|_=>L+4 end)
    ltac:(intros [|[|i]];assumption) ltac:(change (16<=seed L+11);lia)) as HC.
  change (16*(((L+4)+complete_mass L+1)*complete_mass L)<=tower (4*L+50+30) (seed L+11+10)) in HC.
  replace (16*(((L+4)+complete_mass L+1)*complete_mass L))
    with (16*((L+4)+complete_mass L+1)*complete_mass L) in HC by nia.
  unfold code_bound;replace (4*L+80) with (4*L+50+30) by lia;
    replace (seed L+21) with (seed L+11+10) by lia;exact HC.
Qed.

Theorem code_bounds_fit L :
  code_bound L<=tower (PositiveNormalizationSuppliedTower.cubic_height 8 300 L) 2.
Proof.
  eapply Nat.le_trans; [apply code_tower|].
  eapply Nat.le_trans; [apply SourceReadbackWitnesses.seed_absorption|].
  apply tower_height_monotone; unfold PositiveNormalizationSuppliedTower.cubic_height,seed;
    cbn [Nat.pow];nia.
Qed.

Corollary code_supplied L p B : PositiveNormalizationSuppliedTower.length_threshold 8 300<=L ->
  2^(L-1)<=p -> tower (p/2) 2<=B -> code_bound L<=B.
Proof.
  intros HL Hp HB; eapply PositiveNormalizationSuppliedTower.supplied_tower_bounds
    with (a:=8) (b:=300) (N:=L) (L:=L) (p:=p); eauto using code_bounds_fit.
Qed.

Corollary code_small L : L<PositiveNormalizationSuppliedTower.length_threshold 8 300 ->
  code_bound L<=tower (PositiveNormalizationSuppliedTower.cubic_height 8 300
    (PositiveNormalizationSuppliedTower.length_threshold 8 300)) 2.
Proof.
  intro HL; eapply PositiveNormalizationSuppliedTower.finite_length_bound
    with (N:=L) (L:=L); eauto using code_bounds_fit.
Qed.

End BinaryTransportBounds.
Print Assumptions BinaryTransportBounds.binary_reduct_code.
Print Assumptions BinaryTransportBounds.code_tower.
Print Assumptions BinaryTransportBounds.code_bounds_fit.
Print Assumptions BinaryTransportBounds.code_supplied.
Print Assumptions BinaryTransportBounds.code_small.
