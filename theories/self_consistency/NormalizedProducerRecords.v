(** The same length-indexed auxiliary table serves every literal producer
    record, including eager siblings, failures, substituted subjects, arguments
    and selected declarations. This composes the actual history coverage. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes ProofBinaryCodec
  ExplicitCompilerPayloadCache PositiveNormalizationMemory
  PositiveNormalizationExecutionTrace PositiveNormalizationExecution PositiveNormalizationSourceExecution
  NormalizedTypeJudgments NormalizedTypingMemory NormalizedSourcePackets
  NormalizedProducerFieldBounds NormalizedProducerTables NormalizedHornRules NormalizedHornUniverse
  FiniteHornTables WorkerReachability WorkerHistoryCoverage ProducerHistoryCoverage.
Module NormalizedProducerRecords.
Import NativeProofCodes.NativeProofCodes ExplicitCompilerPayloadCache.ExplicitCompilerPayloadCache
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecution.PositiveNormalizationExecution
  PositiveNormalizationSourceExecution.PositiveNormalizationSourceExecution
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedSourcePackets.NormalizedSourcePackets
  NormalizedProducerFieldBounds.NormalizedProducerFieldBounds NormalizedProducerTables.NormalizedProducerTables
  NormalizedHornRules.NormalizedHornRules NormalizedHornUniverse.NormalizedHornUniverse
  WorkerReachability.WorkerReachability WorkerHistoryCoverage.WorkerHistoryCoverage
  ProducerHistoryCoverage.ProducerHistoryCoverage.

Definition available L {n} (G:Ctx nat n) t:=
  exists D U (H:ContextData G D) (P:typ D t U),
    FiniteHornTables.accepts (program (universe (code_budget L)))
      (FiniteHornTables.encode_table (fst (table L))) (label (typing D t U))=true /\
    (forall r (Q:typ D U (𝓤 r)),
      FiniteHornTables.accepts (program (universe (code_budget L)))
        (FiniteHornTables.encode_table (fst (table L))) (label (typing D U (𝓤 r)))=true /\
      memory_nodes (typing_memory P)<=resource L /\ memory_nodes (typing_memory Q)<=resource L).

Inductive record_ready L:call_kind->list code->Prop:=
| ready_application stage n (G:Ctx nat n) f u d du out extra:
    available L G (app f u) ->record_ready L AppCall
      (fields stage 0 n (encode_term f) d (encode_term u) du out extra)
| ready_substitution kind stage m n (G:Ctx nat (S m+n)) t u d du out extra:
    kind<>AppCall ->available L G t ->available L (G ◁ⁱ u) (t ◁ᵢ u) ->
    available L (@shrink nat (S m) n G) u ->
    available L (@shrink nat (S m) n G) (@squeeze nat m n G) ->record_ready L kind
      (fields stage m n (encode_term t) d (encode_term u) du out extra)
| ready_source n (G:Ctx nat n) p out extra:
    available L G (subject p) ->record_ready L NormalCall (source_fields G p out extra).

Theorem located_record_ready k (base:Ctx nat k) source L kind fs:
  (forall n (G:Ctx nat n) t,located base source G t ->available L G t) ->
  located_record base source kind fs ->record_ready L kind fs.
Proof.
  intros HQ HR;destruct HR.
  - eapply ready_application;apply HQ;exact H.
  - destruct H0 as [HT [HS [HU HA]]].
    eapply ready_substitution;[exact H|apply HQ;exact HT|apply HQ;exact HS|apply HQ;exact HU|apply HQ;exact HA].
  - eapply ready_source;apply HQ;exact H.
Qed.
Theorem binary_records p c HC source A E kind fs:
  ProofBinaryCodec.decode p=Some c ->
  occurs kind fs (execution (produce_run ε (ready_translation c HC source A E))) ->
  record_ready (ProofBinaryCodec.bitlength p) kind fs.
Proof.
  intros HD HO;eapply located_record_ready with (base:=ε) (source:=subject (ready_translation c HC source A E)).
  - intros n G t HR;exact (binary_ready_table p c HC source A E n G t HD HR).
  - exact (source_record_covered _ ε (ready_translation c HC source A E) kind fs
      (proj1 (ready_translation_checked c HC source A E)) HO).
Qed.
Corollary binary_history_table p c HC source A E:
  ProofBinaryCodec.decode p=Some c ->let L:=ProofBinaryCodec.bitlength p in
  code_budget L+code_size (FiniteHornTables.encode_table (fst (table L)))+snd (table L)<=resource L /\
  (forall kind fs,occurs kind fs (execution (produce_run ε (ready_translation c HC source A E))) ->
    record_ready L kind fs).
Proof. intros HD L;split;[apply resources|];intros kind fs HO;exact (binary_records p c HC source A E kind fs HD HO). Qed.
End NormalizedProducerRecords.
Print Assumptions NormalizedProducerRecords.located_record_ready.
Print Assumptions NormalizedProducerRecords.binary_records.
Print Assumptions NormalizedProducerRecords.binary_history_table.
