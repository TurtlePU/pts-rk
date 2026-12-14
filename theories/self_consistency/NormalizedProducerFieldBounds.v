(** Every located subject of the literal source producer has complete
    auxiliary fields/scopes in original binary length and linear grade support.
    The bound includes eager and failed worker histories via their previously
    proved located-record coverage. No successful producer outcome is assumed. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes ProofBinaryCodec
  ExplicitJudgments ExplicitProofChecker ExplicitRuleCodes ExplicitSourceSize
  ExplicitSourceCompression ExplicitCompressedCompiler SortRenaming RankCompression
  ExplicitCompilerPayloadCache NativeProofCodes
  NormalizedTypeJudgments NormalizedTypingMemory NormalizedSourcePackets NormalizedSourceCoverage
  NormalizedGradeSupport NormalizedScopeFields NormalizedBinaryInitialization
  NormalizedSourceReductBounds NormalizedScopedFields NormalizedScopedSupport
  CertificateTermFocus WorkerReachability.
Module NormalizedProducerFieldBounds.
Import ExplicitProofChecker.ExplicitProofChecker ExplicitRuleCodes.ExplicitRuleCodes
  ExplicitSourceSize.ExplicitSourceSize ExplicitSourceCompression.ExplicitSourceCompression
  ExplicitCompressedCompiler.ExplicitCompressedCompiler
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedSourcePackets.NormalizedSourcePackets NormalizedSourceCoverage.NormalizedSourceCoverage
  NormalizedGradeSupport.NormalizedGradeSupport NormalizedScopeFields.NormalizedScopeFields
  NormalizedBinaryInitialization.NormalizedBinaryInitialization
  NormalizedSourceReductBounds.NormalizedSourceReductBounds
  CertificateTermFocus.CertificateTermFocus WorkerReachability.WorkerReachability.

Definition grade L:=S (S (2*L)).
Definition field L:=tower (reduct_binary_height L) 2.
Definition bounded {n G t T} (P:@typ n G t T) L:=
  typ_supported (grade L) P /\ typing_fields P<=field L /\ typing_scopes P<=field L.

Theorem compressed_located k G source A (d:@ExplicitJudgments.ExplicitJudgments.typ k G source A) L:
  code_size (quote_typing d)<=L ->let rho:=compress (typing_support d) in
  forall D (H:ContextData (relabel_context rho G) D)
    (P:TypePacket D (relabel rho source) (relabel rho A)) n (F E:Ctx nat n) t U
    (HE:ContextData F E) (Q:typ E t U),
  located (relabel_context rho G) (relabel rho source) F t ->bounded Q L.
Proof.
  intros HL rho D H P n F E t U HE Q HR.
  destruct (compressed_packet_support _ _ _ _ d L HL D H P) as [_ [HP _]].
  destruct (compressed_packet_reducts _ _ _ _ d L HL D H P) as [HT _].
  unfold bounded;split.
  - exact (NormalizedScopedSupport.NormalizedScopedSupport.located_any _ _ _ _ _ H (packet_typing P)
      (2*L) _ _ _ _ _ HE Q HP HR).
  - exact (NormalizedScopedFields.NormalizedScopedFields.located_any _ _ _ _ _ H (packet_typing P)
      (field L) (field L) _ _ _ _ _ HE Q HT HR).
Qed.

Theorem compressed_query k G source A (d:@ExplicitJudgments.ExplicitJudgments.typ k G source A) L:
  code_size (quote_typing d)<=L ->let rho:=compress (typing_support d) in
  forall n (F:Ctx nat n) t,located (relabel_context rho G) (relabel rho source) F t ->
  exists E U (HE:ContextData F E) (Q:typ E t U),bounded Q L.
Proof.
  intros HL rho n F t HR.
  destruct (proj1 (proj2 source_coverage) _ _ _ _ (compress_typing d)) as [D [[H] [P]]].
  change (ContextData (relabel_context rho G) D) in H.
  change (TypePacket D (relabel rho source) (relabel rho A)) in P.
  destruct (compressed_packet_reducts _ _ _ _ d L HL D H P) as [HT _].
  destruct (NormalizedScopedFields.NormalizedScopedFields.located_bounds _ _ _ _ _ H (packet_typing P)
    (field L) (field L) _ _ _ HT HR) as [E [U [HE [Q HQ]]]].
  exists E,U,HE,Q;exact (compressed_located _ _ _ _ d L HL D H P _ _ _ _ _ HE Q HR).
Qed.

Corollary binary_query p c HC k G source A E:
  ProofBinaryCodec.decode p=Some c ->let d:=accepted_derivation c HC k G source A E in
  let rho:=compress (typing_support d) in let L:=ProofBinaryCodec.bitlength p in
  forall n (F:Ctx nat n) t,located (relabel_context rho G) (relabel rho source) F t ->
  exists D U (H:ContextData F D) (Q:typ D t U),bounded Q L.
Proof.
  intros HD d rho L;apply (compressed_query _ _ _ _ d L).
  unfold d;rewrite accepted_quote;pose proof (proj1 (ProofBinaryCodec.decoded_size p c HD));unfold L;lia.
Qed.

Corollary binary_ready_query p c HC source A E n (F:Ctx nat n) t:
  ProofBinaryCodec.decode p=Some c ->
  located ε (NativeProofCodes.NativeProofCodes.subject
    (ExplicitCompilerPayloadCache.ExplicitCompilerPayloadCache.ready_translation c HC source A E)) F t ->
  exists D U (H:ContextData F D) (Q:typ D t U),bounded Q (ProofBinaryCodec.bitlength p).
Proof.
  intros HD HR.
  pose proof (proj1 (proj2 (ExplicitCompilerPayloadCache.ExplicitCompilerPayloadCache.ready_translation_checked
    c HC source A E))) as ES.
  pose proof (proj1 (proj2 (translation_checked c HC 0 ε source A E))) as ET.
  rewrite ES,ET in HR.
  exact (binary_query p c HC 0 ε source A E HD n F t HR).
Qed.
End NormalizedProducerFieldBounds.
Print Assumptions NormalizedProducerFieldBounds.compressed_located.
Print Assumptions NormalizedProducerFieldBounds.compressed_query.
Print Assumptions NormalizedProducerFieldBounds.binary_query.
Print Assumptions NormalizedProducerFieldBounds.binary_ready_query.
