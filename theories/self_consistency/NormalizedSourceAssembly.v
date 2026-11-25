(** Initial auxiliary memory in ORIGINAL source length. Context normalization
    is charged to the original declarations; rank compression precedes bounds.
    This does not yet cover all generated producer queries or EA deduction. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds Rank SortBounds.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateMass ProofBinaryCodec
  ExplicitJudgments ExplicitProofChecker ExplicitRuleCodes ExplicitSourceSize ExplicitCompressedSize
  ExplicitSourceCompression ExplicitCompressedCompiler ExplicitSourceRanks SortRenaming RankCompression
  PositiveNormalizationMemory PositiveNormalizationReadback NormalizationReadbackScripts
  NormalizedTypeJudgments NormalizedTypingMemory NormalizedSourcePackets
  NormalizedGradeSupport NormalizedRawGradeSupport NormalizedSyntaxBounds NormalizedPacketBounds
  NormalizedSourceProfile NormalizedBinaryInitialization NormalizedAssemblyBounds NormalizedSyntaxAssembly.
Module NormalizedSourceAssembly.
Import RankEstimate CertificateMass.CertificateMass ExplicitProofChecker.ExplicitProofChecker
  ExplicitRuleCodes.ExplicitRuleCodes ExplicitSourceSize.ExplicitSourceSize
  ExplicitCompressedSize.ExplicitCompressedSize ExplicitSourceCompression.ExplicitSourceCompression
  ExplicitCompressedCompiler.ExplicitCompressedCompiler
  PositiveNormalizationMemory.PositiveNormalizationMemory PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedSourcePackets.NormalizedSourcePackets NormalizedGradeSupport.NormalizedGradeSupport
  NormalizedRawGradeSupport.NormalizedRawGradeSupport NormalizedSyntaxBounds.NormalizedSyntaxBounds
  NormalizedPacketBounds.NormalizedPacketBounds NormalizedSourceProfile.NormalizedSourceProfile
  NormalizedBinaryInitialization.NormalizedBinaryInitialization
  NormalizedAssemblyBounds.NormalizedAssemblyBounds NormalizedSyntaxAssembly.NormalizedSyntaxAssembly.

Fixpoint context_sources R {n G D} (H:@ContextData n G D):Prop:=
  match H with
  | context_empty=>True
  | context_extend _ _ _ _ _ _ H PA _ _ PAN=>
      context_sources R H /\ typ_supported R PA /\ typ_supported R PAN
  end.
Definition context_stride R:=stride R+2*R+313.
Definition initial_height L:=context_stride (2*L)*L.
Definition initial_cap L:=cap (2*L) (initial_height L).
Definition initial_binary_height L:=initial_height L+2*L+126.

Theorem source_context_support n (G D:Ctx nat n) (H:ContextData G D):
  forall L,ContextLiterals G L -> context_mass G<=L -> context_sources (2*L) H.
Proof.
  induction H as [|n G D A AN a d H IH PA HC ER PAN];intros L HG HM;[exact I|].
  destruct HG as [HG HA];cbn [context_mass] in HM;split;[apply IH;assumption||lia|];split.
  - exact (source_field_support _ _ _ H _ _ PA L HG HA ltac:(lia)).
  - pose proof (context_literals _ _ _ H L HG) as HLD.
    pose proof (context_grades _ _ _ H L HG) as HGD.
    pose proof (sort_grade _ _ _ _ _ PA HLD HA) as Ha.
    pose proof (readback_literals _ _ _ _ ER) as HLA.
    apply (normal_sorted_support _ _ _ _ PAN (2*L)).
    + eapply context_literals_mono;[exact HLD|lia].
    + eapply context_grades_mono;[exact HGD|lia].
    + lia.
    + lia.
    + exact (proj1 (proj1 readback_formed _ _ _ _ ER)).
Qed.

Theorem context_memory_source n (G D:Ctx nat n) (H:ContextData G D):forall R,
  context_sources R H -> n<=cap R (context_stride R*context_mass G) /\
  memory_nodes (context_memory (context_wf _ _ _ H))<=cap R (context_stride R*context_mass G).
Proof.
  induction H as [|n G D A AN a d H IH PA HC ER PAN];intros R HS.
  - rewrite Nat.mul_0_r;change (0<=R+128 /\ 1<=R+128);lia.
  - destruct HS as [HP [HPA HPAN]];destruct (IH R HP) as [Hn HW].
    pose (h:=context_stride R*context_mass G).
    pose proof (syntax_memory _ _ _ _ PA (context_wf _ _ _ H) R h HPA Hn HW) as HA.
    pose (hA:=h+stride R*nodes A);fold hA in HA.
    assert (HnA:n<=cap R hA) by (eapply Nat.le_trans;[exact Hn|apply cap_mono;unfold hA;lia]).
    pose proof (readback_memory _ _ _ _ PA _ _ _ PAN R hA HPA HPAN ER HnA HA) as HN.
    pose proof (proj1 (proj1 readback_formed _ _ _ _ ER)) as HNA.
    destruct (extension_memory _ _ _ _ PAN HNA R (hA+2*R+297)
      ltac:(eapply Nat.le_trans;[exact HnA|apply cap_mono;lia]) HN) as [Hn' HW'].
    assert (HE:cap R (hA+2*R+297+16)<=cap R (context_stride R*context_mass (G&A))).
    { apply cap_mono;unfold hA,h,context_stride;cbn [context_mass];nia. }
    split;[lia|].
    change (memory_nodes (context_memory (wf_extend D AN a PAN HNA))<=cap R (context_stride R*context_mass (G&A))).
    lia.
Qed.

Theorem source_memory n (G D:Ctx nat n) (H:ContextData G D) t T (P:typ D t T) L:
  ContextLiterals G L -> maxRankLiteral t<=L -> context_mass G+nodes t<=L ->
  memory_nodes (typing_memory P)<=initial_cap L.
Proof.
  intros HG HT HM.
  pose proof (source_field_support _ _ _ H _ _ P L HG HT HM) as HP.
  destruct (context_memory_source _ _ _ H (2*L) (source_context_support _ _ _ H L HG ltac:(lia))) as [Hn HW].
  pose proof (syntax_memory _ _ _ _ P (context_wf _ _ _ H) (2*L)
    (context_stride (2*L)*context_mass G) HP Hn HW) as HB.
  eapply Nat.le_trans;[exact HB|];apply cap_mono;unfold initial_height,context_stride;nia.
Qed.
Lemma initial_cap_binary L:initial_cap L<=tower (initial_binary_height L) 2.
Proof.
  unfold initial_cap,cap,initial_binary_height.
  replace (2*L+128) with (2+(2*L+126)) by lia.
  replace (initial_height L+2*L+126) with (initial_height L+(2*L+126)) by lia.
  apply absorb_seed.
Qed.

Theorem compressed_packet_memory n G t A (d:@ExplicitJudgments.ExplicitJudgments.typ n G t A) L:
  code_size (quote_typing d)<=L -> let rho:=compress (typing_support d) in
  forall D (H:ContextData (relabel_context rho G) D)
    (Q:TypePacket D (relabel rho t) (relabel rho A)),
  memory_nodes (context_memory (context_wf _ _ _ H))<=tower (initial_binary_height L) 2 /\
  memory_nodes (typing_memory (packet_typing Q))<=tower (initial_binary_height L) 2 /\
  memory_nodes (typing_memory (raw_type_classifier Q))<=tower (initial_binary_height L) 2.
Proof.
  intros HL rho D H Q.
  assert (HR:forall a,rho a<=L) by (intro a;unfold rho;eapply Nat.le_trans;[apply compressed_rank_bound|exact HL]).
  pose proof (relabeled_context_literals rho L n G HR) as HG.
  pose proof (ExplicitCompressedCompiler.ExplicitCompressedCompiler.typing_fields _ _ _ _ d) as HF.
  pose proof (proj1 (proj2 quoted_size) _ _ _ _ d) as HS.
  assert (HM:context_mass (relabel_context rho G)+nodes (relabel rho t)+nodes (relabel rho A)<=L).
  { rewrite relabel_context_mass,!relabel_nodes;lia. }
  assert (HCtx:memory_nodes (context_memory (context_wf _ _ _ H))<=initial_cap L).
  { destruct (context_memory_source _ _ _ H (2*L) (source_context_support _ _ _ H L HG ltac:(lia))) as [_ HB].
    eapply Nat.le_trans;[exact HB|];apply cap_mono;unfold initial_height;nia. }
  pose proof (source_memory _ _ _ H _ _ (packet_typing Q) L HG
    (ExplicitSourceRanks.relabel_literal_bound rho L HR n t) ltac:(lia)) as HT.
  pose proof (source_memory _ _ _ H _ _ (raw_type_classifier Q) L HG
    (ExplicitSourceRanks.relabel_literal_bound rho L HR n A) ltac:(lia)) as HA.
  pose proof (initial_cap_binary L);repeat split;lia.
Qed.
Corollary binary_packet_memory p c HC n G t A E :
  ProofBinaryCodec.decode p=Some c ->
  let d:=accepted_derivation c HC n G t A E in
  let rho:=compress (typing_support d) in let L:=ProofBinaryCodec.bitlength p in
  forall D (H:ContextData (relabel_context rho G) D)
    (Q:TypePacket D (relabel rho t) (relabel rho A)),
  memory_nodes (context_memory (context_wf _ _ _ H))<=tower (initial_binary_height L) 2 /\
  memory_nodes (typing_memory (packet_typing Q))<=tower (initial_binary_height L) 2 /\
  memory_nodes (typing_memory (raw_type_classifier Q))<=tower (initial_binary_height L) 2.
Proof.
  intros HD d rho L;apply (compressed_packet_memory _ _ _ _ d L).
  unfold d;rewrite accepted_quote;pose proof (proj1 (ProofBinaryCodec.decoded_size p c HD));unfold L;lia.
Qed.

End NormalizedSourceAssembly.
Print Assumptions NormalizedSourceAssembly.source_context_support.
Print Assumptions NormalizedSourceAssembly.context_memory_source.
Print Assumptions NormalizedSourceAssembly.source_memory.
Print Assumptions NormalizedSourceAssembly.compressed_packet_memory.
Print Assumptions NormalizedSourceAssembly.binary_packet_memory.
