(** The measured original full-source translation uses the same common table.
    This closes the distinction between its history and the decorated cache
    history: coverage is proved directly for the actual translated output. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ProofBinaryCodec
  NativeProofCodes ExplicitProofChecker ExplicitRuleCodes ExplicitTranslationExecution
  PositiveNormalizationMemory PositiveNormalizationExecutionTrace PositiveNormalizationSourceExecution
  NormalizedTypeJudgments NormalizedTypingMemory NormalizedSourcePackets NormalizedGradeSupport
  NormalizedProducerFieldBounds NormalizedProducerTables NormalizedProducerRecords
  NormalizedHornRules NormalizedHornUniverse NormalizedTableConstruction NormalizedConstructionBounds
  FiniteHornTables FiniteHornTableExecution WorkerReachability ProducerHistoryCoverage.
Module NormalizedTranslationTables.
Import NativeProofCodes.NativeProofCodes PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationSourceExecution.PositiveNormalizationSourceExecution
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedSourcePackets.NormalizedSourcePackets NormalizedGradeSupport.NormalizedGradeSupport
  NormalizedProducerFieldBounds.NormalizedProducerFieldBounds
  NormalizedProducerRecords.NormalizedProducerRecords NormalizedHornRules.NormalizedHornRules
  WorkerReachability.WorkerReachability ProducerHistoryCoverage.ProducerHistoryCoverage.
Section Closed.
Variable c:code.
Variable HC:ExplicitProofChecker.check c=true.
Variables source A:Term nat 0.
Variable E:ExplicitProofChecker.claim c=ExplicitRuleCodes.encode_judgment (ExplicitRuleCodes.TypingJudgment ε source A).
Let q:=ExplicitTranslationExecution.output c HC 0 ε source A E.
Theorem query_fields p n (G:Ctx nat n) t : ProofBinaryCodec.decode p=Some c->
  located ε (subject q) G t->exists D U (H:ContextData G D) (P:typ D t U),bounded P (ProofBinaryCodec.bitlength p).
Proof.
  intros HD HR;pose (d:=ExplicitTranslationExecution.source c HC 0 ε source A E).
  assert (HL:code_size (ExplicitProofChecker.quote_typing d)<=ProofBinaryCodec.bitlength p).
  { unfold d;rewrite ExplicitTranslationExecution.source_quote;pose proof (proj1 (ProofBinaryCodec.decoded_size p c HD));lia. }
  pose proof (proj1 (proj2 (ExplicitTranslationExecution.output_checked c HC 0 ε source A E))) as ES.
  fold q in ES;rewrite ES in HR.
  exact (compressed_query _ _ _ _ d (ProofBinaryCodec.bitlength p) HL n G t HR).
Qed.
Theorem query_available p n (G:Ctx nat n) t : ProofBinaryCodec.decode p=Some c->
  located ε (subject q) G t->available (ProofBinaryCodec.bitlength p) G t.
Proof.
  intros HD HR;destruct (query_fields p n G t HD HR) as [D [U [H [P HP]]]].
  exists D,U,H,P;split;[exact (NormalizedProducerTables.query_accepted _ _ _ _ P _ HP)|].
  intros r Q;split;[exact (NormalizedProducerTables.classifier_accepted _ _ _ _ P _ Q _ HP)|].
  exact (NormalizedProducerTables.actual_memories _ _ _ _ P _ Q _ HP).
Qed.
Theorem records p kind fs : ProofBinaryCodec.decode p=Some c->
  occurs kind fs (execution (produce_run ε q))->record_ready (ProofBinaryCodec.bitlength p) kind fs.
Proof.
  intros HD HO;eapply located_record_ready with (base:=ε) (source:=subject q).
  - intros n G t HR;exact (query_available p n G t HD HR).
  - apply source_record_covered;[exact (proj1 (ExplicitTranslationExecution.output_checked c HC 0 ε source A E))|exact HO].
Qed.
Theorem history_construction p : ProofBinaryCodec.decode p=Some c->
  let L:=ProofBinaryCodec.bitlength p in let F:=NormalizedProducerTables.code_budget L in
  snd (fst (NormalizedTableConstruction.build F))=
    FiniteHornTables.encode_table (fst (NormalizedProducerTables.table L)) /\
  (forall x,F+code_size (snd (fst (NormalizedTableConstruction.build F)))+
    snd (NormalizedTableConstruction.build F)+
    snd (FiniteHornTableExecution.accepts_run (fst (fst (NormalizedTableConstruction.build F)))
      (snd (fst (NormalizedTableConstruction.build F))) x)<=NormalizedConstructionBounds.resource L) /\
  (forall kind fs,occurs kind fs (execution (produce_run ε q))->record_ready L kind fs).
Proof.
  intros HD L F;split;[rewrite NormalizedTableConstruction.build_value;reflexivity|].
  split;[intro x;apply NormalizedConstructionBounds.all_work|].
  intros kind fs H;exact (records p kind fs HD H).
Qed.
End Closed.
End NormalizedTranslationTables.
Print Assumptions NormalizedTranslationTables.query_fields.
Print Assumptions NormalizedTranslationTables.query_available.
Print Assumptions NormalizedTranslationTables.records.
Print Assumptions NormalizedTranslationTables.history_construction.
