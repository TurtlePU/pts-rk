(** The auxiliary binary packet and the completed original proof memory
    are distinct roots. This initialization starts the uniform path bound
    on the actual lean subject or classifier of any finite source packet. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateMass ProofBinaryCodec ExplicitJudgments
  ExplicitProofChecker ExplicitRuleCodes ExplicitSourceSize ExplicitCompressedSize ExplicitSourceCompression
  ExplicitCompressedCompiler SortRenaming RankCompression PositiveNormalizationMemory PositiveNormalizationMemoryReduction
  NormalizedTypeJudgments NormalizedTypingMemory NormalizedLeanMemory NormalizedScopeFields NormalizedGradeSupport
  NormalizedLiteralSupport NormalizedSourcePackets NormalizedSourceCoverage NormalizedBinaryInitialization
  NormalizedAssemblyBounds NormalizedSourceAssembly NormalizedSourceReductBounds WorkerBodyResetBudget.
Module WorkerBodySourcePackets.
Import CertificateMass.CertificateMass ExplicitProofChecker.ExplicitProofChecker ExplicitRuleCodes.ExplicitRuleCodes
  ExplicitSourceSize.ExplicitSourceSize ExplicitCompressedSize.ExplicitCompressedSize
  ExplicitSourceCompression.ExplicitSourceCompression ExplicitCompressedCompiler.ExplicitCompressedCompiler
  PositiveNormalizationMemory.PositiveNormalizationMemory PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedLeanMemory.NormalizedLeanMemory NormalizedScopeFields.NormalizedScopeFields
  NormalizedGradeSupport.NormalizedGradeSupport NormalizedSourcePackets.NormalizedSourcePackets
  NormalizedAssemblyBounds.NormalizedAssemblyBounds NormalizedSourceAssembly.NormalizedSourceAssembly
  WorkerBodyResetBudget.WorkerBodyResetBudget.

Lemma certificate_start n (G:Ctx nat n) (W:wf G) t T (P:typ G t T) d h :
  wf_supported d W -> typ_supported d P -> n<=cap (S d) h ->
  memory_nodes (typing_memory P)<=cap (S d) h ->
  resources (S d) (h+S d+33) (point G W (lean P)).
Proof.
  intros RW RP Hn M.
  pose proof (proj2 supported_mono _ _ _ _ P d (S d) (Nat.le_succ_diag_r _) RP) as RP'.
  pose proof (proj1 supported_mono _ _ W d (S d) (Nat.le_succ_diag_r _) RW) as RW'.
  pose proof (NormalizedSourceReductBounds.NormalizedSourceReductBounds.initial_descendants
    _ _ _ _ P (S d) h RP' M) as raw.
  pose proof (context_memory_bound _ _ _ _ P W) as WC.
  pose proof (context_scope_memory _ _ W) as WS;pose proof (proj1 fields_retained _ _ W) as WF.
  pose proof (NormalizedLiteralSupport.NormalizedLiteralSupport.supported_literals _ _ _ _ P d RP) as L.
  assert (cap (S d) h<=cap (S d) (h+S d+17)) as le by (apply cap_mono;lia).
  pose proof (cap_linear (S d) (h+S d+17)) as K.
  replace (h+S d+33) with ((h+S d+17)+16) by lia.
  split;[intros v path;specialize (raw _ path);lia|repeat split;assumption||lia].
Qed.

Definition entry {n G D t A} (H:@ContextData n G D) (P:TypePacket D t A) (classifier:bool) :=
  point D (context_wf _ _ _ H) (if classifier then lean (raw_type_classifier P) else lean (packet_typing P)).
Definition grade L:=S (2*L).
Definition height L:=initial_binary_height L+grade L+33.

Theorem compressed_start n G t A (d:@ExplicitJudgments.ExplicitJudgments.typ n G t A) L :
  code_size (quote_typing d)<=L -> let rho:=compress (typing_support d) in
  forall D (H:ContextData (relabel_context rho G) D) (Q:TypePacket D (relabel rho t) (relabel rho A)) b,
  resources (grade L) (height L) (entry H Q b).
Proof.
  intros size rho D H Q b.
  destruct (NormalizedBinaryInitialization.NormalizedBinaryInitialization.compressed_packet_support _ _ _ _ d L
    size D H Q) as [RW [RT [RC _]]].
  destruct (compressed_packet_memory _ _ _ _ d L size D H Q) as [_ [MT MC]].
  pose proof (context_scope_mass _ G) as HG.
  pose proof (ExplicitCompressedCompiler.ExplicitCompressedCompiler.typing_fields _ _ _ _ d) as fields.
  pose proof (proj1 (proj2 quoted_size) _ _ _ _ d) as src.
  pose proof (cap_seed (grade L) (initial_binary_height L)) as seed.
  assert (tower (initial_binary_height L) 2<=cap (grade L) (initial_binary_height L)) as upper
    by (unfold cap;apply tower_monotone;lia).
  unfold entry,height,grade;destruct b;apply certificate_start;try assumption;unfold grade in *;try lia.
  - exact (Nat.le_trans _ _ _ MC upper).
  - exact (Nat.le_trans _ _ _ MT upper).
Qed.

(** This bound takes actual finite packets as input; all later scopes, fields
    and memory sizes depend on the original binary length and rank drop count. *)
Theorem binary_packet_paths p c HC n G t A E : ProofBinaryCodec.decode p=Some c ->
  let d:=accepted_derivation c HC n G t A E in let rho:=compress (typing_support d) in let L:=ProofBinaryCodec.bitlength p in
  forall D (H:ContextData (relabel_context rho G) D) (Q:TypePacket D (relabel rho t) (relabel rho A)) b r j s,
  path r (entry H Q b) j s -> resources (grade L) (height L+(r-j)*cost (grade L)) s.
Proof.
  intros dec d rho L D H Q b r j s trace;eapply uniform;[exact trace|].
  eapply (compressed_start _ _ _ _ d L);unfold d;rewrite accepted_quote.
  pose proof (proj1 (ProofBinaryCodec.decoded_size p c dec));unfold L;lia.
Qed.

(** Native existence uses the previously established all-source packet
    construction. The preceding path bound is uniform in the chosen packet. *)
Corollary native_binary_paths p c HC n G t A E : ProofBinaryCodec.decode p=Some c ->
  let d:=accepted_derivation c HC n G t A E in let rho:=compress (typing_support d) in let L:=ProofBinaryCodec.bitlength p in
  exists D (H:ContextData (relabel_context rho G) D) (Q:TypePacket D (relabel rho t) (relabel rho A)),
  forall b r j s,path r (entry H Q b) j s -> resources (grade L) (height L+(r-j)*cost (grade L)) s.
Proof.
  intros dec d rho L.
  destruct (proj1 (proj2 NormalizedSourceCoverage.NormalizedSourceCoverage.source_coverage) _ _ _ _
    (compress_typing d)) as [D [[H] [Q]]].
  exists D,H,Q;exact (binary_packet_paths p c HC n G t A E dec D H Q).
Qed.
End WorkerBodySourcePackets.
Print Assumptions WorkerBodySourcePackets.certificate_start.
Print Assumptions WorkerBodySourcePackets.binary_packet_paths.
Print Assumptions WorkerBodySourcePackets.native_binary_paths.
