(** Original binary-length initialization for normalized source packets.
    Rank compression precedes the existing all-source coverage construction.
    Both packet classifiers and the syntax-directed strong worker use a
    linear grade budget. This does not bound auxiliary proof-tree mass. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Rank SortBounds.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateMass
  ExplicitJudgments ExplicitProofChecker ExplicitRuleCodes ExplicitSourceSize
  ExplicitSourceCompression ExplicitCompressedSize ExplicitCompressedCompiler ExplicitSourceRanks
  ProofBinaryCodec SortRenaming RankCompression PositiveNormalizationCertificates
  NormalizedTypeJudgments NormalizedSourcePackets NormalizedSourceCoverage
  NormalizedSyntaxBounds NormalizedPacketBounds NormalizedFixedProducer
  NormalizedGradeSupport NormalizedRawGradeSupport.

Module NormalizedBinaryInitialization.
Import RankEstimate CertificateMass.CertificateMass
  ExplicitProofChecker.ExplicitProofChecker ExplicitRuleCodes.ExplicitRuleCodes
  ExplicitSourceSize.ExplicitSourceSize ExplicitSourceCompression.ExplicitSourceCompression
  ExplicitCompressedSize.ExplicitCompressedSize ExplicitCompressedCompiler.ExplicitCompressedCompiler
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedSourcePackets.NormalizedSourcePackets
  NormalizedSourceCoverage.NormalizedSourceCoverage
  NormalizedSyntaxBounds.NormalizedSyntaxBounds NormalizedPacketBounds.NormalizedPacketBounds
  NormalizedGradeSupport.NormalizedGradeSupport NormalizedRawGradeSupport.NormalizedRawGradeSupport.

Lemma relabeled_context_literals rho R n (G : Ctx nat n) :
  (forall a,rho a<=R) -> ContextLiterals (relabel_context rho G) R.
Proof.
  intro HR; induction G; cbn [relabel_context ContextLiterals]; [exact I|].
  split; [exact IHG|exact (ExplicitSourceRanks.relabel_literal_bound _ _ HR _ t)].
Qed.

Theorem compressed_initialization n G t A (d : @ExplicitJudgments.ExplicitJudgments.typ n G t A) L :
  code_size (quote_typing d)<=L ->
  let rho:=compress (typing_support d) in
  exists D (H : ContextData (relabel_context rho G) D)
    (Q : TypePacket D (relabel rho t) (relabel rho A)),
    ContextLiterals D L /\ ContextGrades D (2*L) /\
    type_grade Q<=2*L /\ maxRankLiteral (normal_type Q)<=L /\
    (forall r,typ D (normal_type Q) (𝓤 r) -> r<=2*L) /\
    exists e,NormalizedFixedProducer.produce (2*L) (relabel rho t)=Some e /\
      checkN (relabel rho t) e=true.
Proof.
  intros HL rho.
  assert (HR : forall a,rho a<=L).
  { intro a; unfold rho; eapply Nat.le_trans; [apply compressed_rank_bound|exact HL]. }
  pose proof (relabeled_context_literals rho L n G HR) as HG.
  pose proof (ExplicitSourceRanks.relabel_literal_bound rho L HR n t) as HT.
  pose proof (ExplicitSourceRanks.relabel_literal_bound rho L HR n A) as HA.
  pose proof (typing_fields _ _ _ _ d) as HF.
  pose proof (proj1 (proj2 quoted_size) _ _ _ _ d) as HS.
  destruct (proj1 (proj2 source_coverage) _ _ _ _ (compress_typing d)) as [D [[H] [Q]]].
  change (ContextData (relabel_context rho G) D) in H.
  change (TypePacket D (relabel rho t) (relabel rho A)) in Q.
  pose proof (context_literals _ _ _ H L HG) as HLD.
  pose proof (context_grades _ _ _ H L HG) as HGD.
  rewrite relabel_context_mass in HGD.
  pose proof (packet_grade _ _ _ H _ _ Q L HG HA) as HQ.
  rewrite relabel_nodes in HQ.
  pose proof (packet_normal_literals _ _ _ _ Q) as HNQ.
  assert (HC : forall r,typ D (normal_type Q) (𝓤 r) -> r<=2*L).
  { intros r PR.
    pose proof (subject_classifier_grade _ _ _ H _ _ (packet_typing Q) L HG HT r PR) as Hb.
    rewrite relabel_context_mass,relabel_nodes in Hb; lia. }
  assert (HP : exists e,NormalizedFixedProducer.produce (2*L) (relabel rho t)=Some e /\
      checkN (relabel rho t) e=true).
  { eapply NormalizedFixedProducer.producer_admission with
      (G:=D) (T:=normal_type Q) (R:=L+context_mass G).
    - exact (packet_typing Q).
    - eapply context_literals_mono; [exact HLD|lia].
    - exact HGD.
    - lia.
    - rewrite relabel_nodes; lia. }
  exists D,H,Q; split; [exact HLD|]; split.
  - eapply context_grades_mono; [exact HGD|lia].
  - split; [lia|]; split; [lia|]; split; assumption.
Qed.

Theorem compressed_packet_support n G t A (d : @ExplicitJudgments.ExplicitJudgments.typ n G t A) L :
  code_size (quote_typing d)<=L ->
  let rho:=compress (typing_support d) in
  forall D (H : ContextData (relabel_context rho G) D)
    (Q : TypePacket D (relabel rho t) (relabel rho A)),
    wf_supported (2*L) (context_wf _ _ _ H) /\
    typ_supported (2*L) (packet_typing Q) /\
    typ_supported (2*L) (raw_type_classifier Q) /\
    NormalizedFixedProducer.produce (2*L) (relabel rho A)=Some (type_certificate Q).
Proof.
  intros HL rho D H Q.
  assert (HR : forall a,rho a<=L).
  { intro a; unfold rho; eapply Nat.le_trans; [apply compressed_rank_bound|exact HL]. }
  pose proof (relabeled_context_literals rho L n G HR) as HG.
  pose proof (ExplicitSourceRanks.relabel_literal_bound rho L HR n t) as HT.
  pose proof (ExplicitSourceRanks.relabel_literal_bound rho L HR n A) as HA.
  pose proof (typing_fields _ _ _ _ d) as HF.
  pose proof (proj1 (proj2 quoted_size) _ _ _ _ d) as HS.
  pose proof (context_literals _ _ _ H L HG) as HLD.
  pose proof (context_grades _ _ _ H L HG) as HGD.
  rewrite relabel_context_mass in HGD.
  set (R:=L+context_mass G); fold R in HGD.
  assert (HLR : ContextLiterals D R) by (eapply context_literals_mono; [exact HLD|unfold R; lia]).
  split.
  - apply (proj1 normal_support).
    + eapply context_literals_mono; [exact HLD|lia].
    + eapply context_grades_mono; [exact HGD|unfold R; lia].
  - split.
    + pose proof (raw_support _ _ _ _ (packet_typing Q) R HLR HGD ltac:(unfold R; lia)) as HP.
      rewrite relabel_nodes in HP.
      eapply (proj2 supported_mono); [|exact HP]; unfold R; lia.
    + split.
      * pose proof (raw_support _ _ _ _ (raw_type_classifier Q) R HLR HGD ltac:(unfold R; lia)) as HP.
        rewrite relabel_nodes in HP.
        eapply (proj2 supported_mono); [|exact HP]; unfold R; lia.
      * eapply NormalizedFixedProducer.canonical_output with
          (G:=D) (T:=𝓤 (type_grade Q)) (P:=raw_type_classifier Q) (R:=R); try assumption.
        -- unfold R; lia.
        -- rewrite relabel_nodes; unfold R; lia.
        -- exact (type_checked Q).
Qed.

Corollary binary_initialization p c HC n G t A E :
  ProofBinaryCodec.decode p=Some c ->
  let d:=accepted_derivation c HC n G t A E in
  let rho:=compress (typing_support d) in
  let L:=ProofBinaryCodec.bitlength p in
  exists D (H : ContextData (relabel_context rho G) D)
    (Q : TypePacket D (relabel rho t) (relabel rho A)),
    ContextLiterals D L /\ ContextGrades D (2*L) /\
    type_grade Q<=2*L /\ maxRankLiteral (normal_type Q)<=L /\
    (forall r,typ D (normal_type Q) (𝓤 r) -> r<=2*L) /\
    exists e,NormalizedFixedProducer.produce (2*L) (relabel rho t)=Some e /\
      checkN (relabel rho t) e=true.
Proof.
  intros HD d rho L; apply compressed_initialization.
  unfold d; rewrite accepted_quote.
  pose proof (proj1 (ProofBinaryCodec.decoded_size p c HD)); unfold L; lia.
Qed.

End NormalizedBinaryInitialization.
Print Assumptions NormalizedBinaryInitialization.compressed_initialization.
Print Assumptions NormalizedBinaryInitialization.compressed_packet_support.
Print Assumptions NormalizedBinaryInitialization.binary_initialization.
