(** The actual translated producer's contexts retain bounded ORIGINAL raw
    declaration classifiers, in the same original-binary-length budget. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction.
From PTSrk.SelfConsistency Require Import StructuralCodes ProofBinaryCodec
  ExplicitJudgments ExplicitProofChecker ExplicitRuleCodes ExplicitSourceCompression
  ExplicitTranslationExecution SortRenaming RankCompression NativeProofCodes
  NormalizedTypeJudgments NormalizedTypingMemory NormalizedScopeFields NormalizedSourcePackets
  NormalizedSourceCoverage NormalizedGradeSupport NormalizedLiteralSupport NormalizedBinaryInitialization
  NormalizedSourceReductBounds NormalizedProducerFieldBounds NormalizedContextDeclarations
  WorkerReachability.
Module NormalizedTranslationContexts.
Import ExplicitSourceCompression.ExplicitSourceCompression
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedScopeFields.NormalizedScopeFields NormalizedSourcePackets.NormalizedSourcePackets
  NormalizedSourceCoverage.NormalizedSourceCoverage NormalizedGradeSupport.NormalizedGradeSupport
  NormalizedLiteralSupport.NormalizedLiteralSupport NormalizedBinaryInitialization.NormalizedBinaryInitialization
  NormalizedSourceReductBounds.NormalizedSourceReductBounds
  NormalizedProducerFieldBounds.NormalizedProducerFieldBounds
  NormalizedContextDeclarations.NormalizedContextDeclarations WorkerReachability.WorkerReachability.
Section Closed.
Variable c:code.
Variable HC:ExplicitProofChecker.check c=true.
Variables source A:Term nat 0.
Variable E:ExplicitProofChecker.claim c=ExplicitRuleCodes.encode_judgment (ExplicitRuleCodes.TypingJudgment ε source A).
Let q:=ExplicitTranslationExecution.output c HC 0 ε source A E.
Theorem query_declarations p n (G:Ctx nat n) t : ProofBinaryCodec.decode p=Some c->
  located ε (NativeProofCodes.subject q) G t->
  exists D U (H:ContextData G D) (P:typ D t U),
    declarations (grade (ProofBinaryCodec.bitlength p)) (field (ProofBinaryCodec.bitlength p))
      (field (ProofBinaryCodec.bitlength p)) G D /\
    NormalizedProducerFieldBounds.bounded P (ProofBinaryCodec.bitlength p).
Proof.
  intros HD HR;pose (d:=ExplicitTranslationExecution.source c HC 0 ε source A E).
  set (L:=ProofBinaryCodec.bitlength p).
  assert (HL:code_size (ExplicitProofChecker.quote_typing d)<=L).
  { unfold d;rewrite ExplicitTranslationExecution.source_quote;pose proof (proj1 (ProofBinaryCodec.decoded_size p c HD));unfold L;lia. }
  destruct (proj1 (proj2 source_coverage) _ _ _ _ (compress_typing d)) as [D [[H] [P]]].
  change (ContextData ε D) in H;dependent elimination D.
  pose proof (proj1 (proj2 (ExplicitTranslationExecution.output_checked c HC 0 ε source A E))) as ES.
  fold q d in ES;rewrite ES in HR.
  destruct (compressed_packet_support _ _ _ _ d L HL ε H P) as [_ [HP _]].
  destruct (compressed_packet_reducts _ _ _ _ d L HL ε H P) as [HF _].
  apply (closed_located _ _ (packet_typing P) (grade L) (field L) (field L) n G t);[|exact HR].
  intros u U Q HE;destruct (HF _ _ Q HE) as [HQF HQK].
  split;[|split;assumption].
  eapply (proj2 supported_mono);[|apply (reduct_support _ _ _ _ (packet_typing P) (2*L));eassumption].
  unfold grade;lia.
Qed.
End Closed.
End NormalizedTranslationContexts.
Print Assumptions NormalizedTranslationContexts.query_declarations.
