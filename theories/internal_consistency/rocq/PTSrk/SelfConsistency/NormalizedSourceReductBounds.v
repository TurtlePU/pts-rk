(** Complete actual reduct fields and scopes in ORIGINAL binary source
    length. One initial memory budget is reused for arbitrary reduction paths. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Reduction.
From PTSrk.NormalizationComplexity Require Import Bounds Rank SortBounds.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateMass ProofBinaryCodec
  ExplicitJudgments ExplicitProofChecker ExplicitRuleCodes ExplicitSourceSize ExplicitCompressedSize
  ExplicitSourceCompression ExplicitCompressedCompiler ExplicitSourceRanks SortRenaming RankCompression
  PositiveNormalizationMemory PositiveNormalizationMemoryReduction PositiveNormalizationMemoryBounds
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypingMemory NormalizedSourcePackets
  NormalizedGradeSupport NormalizedRawGradeSupport NormalizedSyntaxBounds NormalizedSourceProfile
  NormalizedRedexAllowance NormalizedLeanMemory NormalizedLeanReadback NormalizedLeanBudgets
  NormalizedScopeFields NormalizedAssemblyBounds NormalizedSyntaxAssembly NormalizedSourceAssembly NormalizedBinaryInitialization
  NormalizedRawFieldCompletion MemoryPruning.
Module NormalizedSourceReductBounds.
Import RankEstimate CertificateMass.CertificateMass
  ExplicitProofChecker.ExplicitProofChecker ExplicitRuleCodes.ExplicitRuleCodes ExplicitSourceSize.ExplicitSourceSize
  ExplicitCompressedSize.ExplicitCompressedSize ExplicitSourceCompression.ExplicitSourceCompression
  ExplicitCompressedCompiler.ExplicitCompressedCompiler
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypingMemory.NormalizedTypingMemory NormalizedSourcePackets.NormalizedSourcePackets
  NormalizedGradeSupport.NormalizedGradeSupport NormalizedRawGradeSupport.NormalizedRawGradeSupport
  NormalizedSyntaxBounds.NormalizedSyntaxBounds NormalizedSourceProfile.NormalizedSourceProfile
  NormalizedRedexAllowance.NormalizedRedexAllowance NormalizedLeanMemory.NormalizedLeanMemory
  NormalizedLeanReadback.NormalizedLeanReadback NormalizedLeanBudgets.NormalizedLeanBudgets
  NormalizedScopeFields.NormalizedScopeFields NormalizedAssemblyBounds.NormalizedAssemblyBounds
  NormalizedSyntaxAssembly.NormalizedSyntaxAssembly NormalizedSourceAssembly.NormalizedSourceAssembly
  NormalizedRawFieldCompletion.NormalizedRawFieldCompletion.

Theorem initial_descendants n (G:Ctx nat n) t T (P:typ G t T) R h:
  typ_supported R P ->memory_nodes (typing_memory P)<=cap R h ->
  Bounded (lean P) (cap R (h+R+17)).
Proof.
  intros HP HM v HV.
  eapply Nat.le_trans.
  - eapply MemoryPruning.MemoryPruning.descendant_bound;
      [apply lean_pruned|exact (typing_memory_normal _ _ _ _ P R HP)|exact HV].
  - eapply Nat.le_trans; [apply memory_rounds_nodes|].
    eapply Nat.le_trans with (m:=tower (S R) (2*cap R h+2));
      [apply tower_monotone;lia|apply cap_readback].
Qed.

Theorem complete_reduct_cap n (G:Ctx nat n) t T (P:typ G t T) R h u U (Q:typ G u U):
  typ_supported R P ->n<=cap R h ->memory_nodes (typing_memory P)<=cap R h ->
  reduces_to nat n t u ->
  typing_fields Q<=cap R (h+R+33) /\ typing_scopes Q<=cap R (h+R+33).
Proof.
  intros HP Hn HM HR;pose (W:=context_of_typ P).
  pose proof (initial_descendants _ _ _ _ P R h HP HM) as HB.
  pose proof (context_memory_bound _ _ _ _ P W) as HWM.
  pose proof (proj1 fields_retained _ _ W) as HWF.
  pose proof (context_scope_memory _ _ W) as HWK.
  pose proof (cap_mono R h (h+R+17) ltac:(lia)) as HH.
  destruct (complete_reduct _ _ _ _ P _ _ Q W _ HB ltac:(lia) ltac:(lia) HR) as [HF HK].
  pose proof (cap_linear R (h+R+17)) as HL.
  replace (h+R+17+16) with (h+R+33) in HL by lia;split;lia.
Qed.

Definition reduct_height L:=initial_height L+2*L+33.
Definition reduct_cap L:=cap (2*L) (reduct_height L).
Definition reduct_binary_height L:=reduct_height L+2*L+126.
Lemma reduct_binary_polynomial L:reduct_binary_height L=12*L*L+1317*L+159.
Proof. unfold reduct_binary_height,reduct_height,initial_height,context_stride,stride;nia. Qed.
Lemma reduct_cap_binary L:reduct_cap L<=tower (reduct_binary_height L) 2.
Proof.
  unfold reduct_cap,cap,reduct_binary_height.
  replace (2*L+128) with (2+(2*L+126)) by lia.
  replace (reduct_height L+2*L+126) with (reduct_height L+(2*L+126)) by lia.
  apply absorb_seed.
Qed.

Theorem source_reduct n (G D:Ctx nat n) (H:ContextData G D) t T (P:typ D t T) L u U (Q:typ D u U):
  ContextLiterals G L ->maxRankLiteral t<=L ->context_mass G+nodes t<=L ->
  reduces_to nat n t u ->typing_fields Q<=reduct_cap L /\ typing_scopes Q<=reduct_cap L.
Proof.
  intros HG HT HM HR.
  pose proof (source_field_support _ _ _ H _ _ P L HG HT HM) as HP.
  pose proof (source_memory _ _ _ H _ _ P L HG HT HM) as HMem.
  destruct (context_memory_source _ _ _ H (2*L)
    (source_context_support _ _ _ H L HG ltac:(lia))) as [Hn _].
  assert (Hn':n<=initial_cap L).
  { eapply Nat.le_trans;[exact Hn|];apply cap_mono;unfold initial_height;nia. }
  exact (complete_reduct_cap _ _ _ _ P (2*L) (initial_height L) _ _ Q HP Hn' HMem HR).
Qed.

Theorem compressed_packet_reducts n G t A (d:@ExplicitJudgments.ExplicitJudgments.typ n G t A) L:
  code_size (quote_typing d)<=L ->let rho:=compress (typing_support d) in
  forall D (H:ContextData (relabel_context rho G) D)
    (Q:TypePacket D (relabel rho t) (relabel rho A)),
  (forall u U (P:typ D u U),reduces_to nat n (relabel rho t) u ->
    typing_fields P<=tower (reduct_binary_height L) 2 /\ typing_scopes P<=tower (reduct_binary_height L) 2) /\
  (forall u U (P:typ D u U),reduces_to nat n (relabel rho A) u ->
    typing_fields P<=tower (reduct_binary_height L) 2 /\ typing_scopes P<=tower (reduct_binary_height L) 2).
Proof.
  intros HL rho D H Q.
  assert (HR:forall a,rho a<=L) by (intro a;unfold rho;eapply Nat.le_trans;[apply compressed_rank_bound|exact HL]).
  pose proof (NormalizedBinaryInitialization.NormalizedBinaryInitialization.relabeled_context_literals rho L n G HR) as HG.
  pose proof (ExplicitCompressedCompiler.ExplicitCompressedCompiler.typing_fields _ _ _ _ d) as HF.
  pose proof (proj1 (proj2 quoted_size) _ _ _ _ d) as HS.
  assert (HM:context_mass (relabel_context rho G)+nodes (relabel rho t)+nodes (relabel rho A)<=L).
  { rewrite relabel_context_mass,!relabel_nodes;lia. }
  pose proof (reduct_cap_binary L) as HC.
  split;intros u U P HE.
  - destruct (source_reduct _ _ _ H _ _ (packet_typing Q) L _ _ P HG
      (ExplicitSourceRanks.relabel_literal_bound rho L HR n t) ltac:(lia) HE) as [HB HK];split;lia.
  - destruct (source_reduct _ _ _ H _ _ (raw_type_classifier Q) L _ _ P HG
      (ExplicitSourceRanks.relabel_literal_bound rho L HR n A) ltac:(lia) HE) as [HB HK];split;lia.
Qed.
Corollary binary_packet_reducts p c HC n G t A E:
  ProofBinaryCodec.decode p=Some c ->
  let d:=accepted_derivation c HC n G t A E in
  let rho:=compress (typing_support d) in let L:=ProofBinaryCodec.bitlength p in
  forall D (H:ContextData (relabel_context rho G) D)
    (Q:TypePacket D (relabel rho t) (relabel rho A)),
  (forall u U (P:typ D u U),reduces_to nat n (relabel rho t) u ->
    typing_fields P<=tower (reduct_binary_height L) 2 /\ typing_scopes P<=tower (reduct_binary_height L) 2) /\
  (forall u U (P:typ D u U),reduces_to nat n (relabel rho A) u ->
    typing_fields P<=tower (reduct_binary_height L) 2 /\ typing_scopes P<=tower (reduct_binary_height L) 2).
Proof.
  intros HD d rho L;apply (compressed_packet_reducts _ _ _ _ d L).
  unfold d;rewrite accepted_quote;pose proof (proj1 (ProofBinaryCodec.decoded_size p c HD));unfold L;lia.
Qed.
End NormalizedSourceReductBounds.
Print Assumptions NormalizedSourceReductBounds.initial_descendants.
Print Assumptions NormalizedSourceReductBounds.complete_reduct_cap.
Print Assumptions NormalizedSourceReductBounds.source_reduct.
Print Assumptions NormalizedSourceReductBounds.compressed_packet_reducts.
Print Assumptions NormalizedSourceReductBounds.binary_packet_reducts.
