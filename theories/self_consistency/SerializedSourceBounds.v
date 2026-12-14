(** Original binary-source bounds including field construction and the complete
    emitted binary history. Translation and eager producer execution are charged
    once; no stored-data theorem is silently used as a serialization-time theorem. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes ProofBinaryCodec NativeProofCodes
  ExplicitProofChecker ExplicitRuleCodes ExplicitTranslationExecution ExplicitTranslationResources
  PositiveNormalizationCertificates PositiveNormalizationSerialization PositiveNormalizationSourceCoverage
  PositiveNormalizationExecutionTrace PositiveNormalizationExecutionAccounting PositiveNormalizationSourceExecution
  StructuralSerializationExecution NormalizedHornProgramBounds SerializationAccounting SerializedSourceExecution
  HistorySerializationExecution NormalizedAssemblyBounds ElementaryTowerEnvelopes.
Module SerializedSourceBounds.
Import NativeProofCodes.NativeProofCodes PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
  SerializationAccounting.SerializationAccounting NormalizedAssemblyBounds.NormalizedAssemblyBounds
  ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.
Definition finish {n} (G:Ctx nat n) (p:Certificate n) :=
  let r:=SerializedSourceExecution.produce_run G p in
  let h:=HistorySerializationExecution.binary_run (execution r) in
  ((outcome r,fst h),2+main_calls r+primitive_charge r+snd h).
Theorem finish_value n (G:Ctx nat n) (p:Certificate n) : fst (finish G p)=
  (PositiveNormalizationSourceCoverage.produce G p,
   ProofBinaryCodec.encode (encode_history (execution (PositiveNormalizationSourceExecution.produce_run G p)))).
Proof. unfold finish;cbn [fst];rewrite SerializedSourceExecution.outcome_value,
  HistorySerializationExecution.binary_value,SerializedSourceExecution.history_value;reflexivity. Qed.
Definition budget R:=2+(factor R+1)*R+128*(R+1)^2.
Theorem finish_work n (G:Ctx nat n) (p:Certificate n) R :
  run_resource encodeN (PositiveNormalizationSourceExecution.produce_run G p)<=R ->
  code_size (encode_history (execution (PositiveNormalizationSourceExecution.produce_run G p)))<=R ->
  snd (finish G p)<=budget R.
Proof.
  intros HR HH;pose proof (SerializedSourceExecution.serialization_work n G p R HR) as HW.
  pose proof (HistorySerializationExecution.binary_work
    (execution (SerializedSourceExecution.produce_run G p))) as HB.
  rewrite SerializedSourceExecution.history_value in HB.
  assert (HP:(code_size (encode_history (execution (PositiveNormalizationSourceExecution.produce_run G p)))+1)^2
    <=(R+1)^2) by (apply Nat.pow_le_mono_l;lia).
  change (2+main_calls (SerializedSourceExecution.produce_run G p)+
    primitive_charge (SerializedSourceExecution.produce_run G p)+
    snd (HistorySerializationExecution.binary_run
      (execution (SerializedSourceExecution.produce_run G p)))<=budget R).
  rewrite SerializedSourceExecution.history_value;unfold budget;lia.
Qed.
Definition magnitude_expression e:=Product (Sum (Power (Constant 2) e) (Constant 3)) (Sum e (Constant 1)).
Definition factor_expression e:=Sum (Product (Constant 32) (Sum (magnitude_expression e) (Constant 1))) (Constant 1).
Definition budget_expression e:=Sum (Sum (Constant 2) (Product (Sum (factor_expression e) (Constant 1)) e))
  (Product (Constant 128) (Power (Sum e (Constant 1)) (Constant 2))).
Definition total_expression:=Sum (Input 0) (budget_expression (Input 0)).
Lemma expression_value R : value total_expression (fun _=>R)=R+budget R.
Proof. reflexivity. Qed.
Theorem budget_cap R h : R<=cap 0 h ->R+budget R<=cap 0 (h+48).
Proof.
  intro HR;pose proof (cap_expression total_expression 0 h (fun _=>R) (fun _=>HR)
    ltac:(vm_compute;lia)) as H;rewrite expression_value in H.
  eapply Nat.le_trans;[exact H|];apply cap_mono.
  assert (HD:depth total_expression=11) by reflexivity;lia.
Qed.
Section Closed.
Variable c:code.
Variable HC:ExplicitProofChecker.check c=true.
Variables source A:Term nat 0.
Variable E:ExplicitProofChecker.claim c=ExplicitRuleCodes.encode_judgment (ExplicitRuleCodes.TypingJudgment ε source A).
Let q:=ExplicitTranslationExecution.output c HC 0 ε source A E.
Definition work p:=ExplicitTranslationExecution.translation_work c HC 0 ε source A E p+snd (finish ε q).
Definition height L:=19*(L+1)^3+400.
Theorem original_binary_work p : ProofBinaryCodec.decode p=Some c ->
  work p<=tower (height (ProofBinaryCodec.bitlength p)) 2.
Proof.
  intro HD;set (L:=ProofBinaryCodec.bitlength p).
  destruct (ExplicitTranslationResources.binary_resources c HC source A E p HD) as [HR HH].
  pose proof (ExplicitTranslationResources.translation_work_resources c HC source A E p HD) as HT.
  fold q L in HR,HH;fold L in HT.
  set (R:=tower (19*(S L)^3+149) 2) in *.
  pose proof (finish_work 0 ε q R HR HH) as HF.
  assert (HCAP:R<=cap 0 (19*(S L)^3+149)) by (unfold R,cap;apply tower_monotone;lia).
  pose proof (budget_cap R _ HCAP) as HB.
  assert (HC':cap 0 (19*(S L)^3+149+48)<=tower (height L) 2).
  { unfold cap,height;change (tower (19*(S L)^3+149+48) (2+126)<=tower (19*(L+1)^3+400) 2).
    eapply Nat.le_trans;[apply absorb_seed|apply tower_height_monotone;replace (S L) with (L+1) by lia;lia]. }
  unfold work;fold q;lia.
Qed.
End Closed.
End SerializedSourceBounds.
Print Assumptions SerializedSourceBounds.finish_value.
Print Assumptions SerializedSourceBounds.finish_work.
Print Assumptions SerializedSourceBounds.budget_cap.
Print Assumptions SerializedSourceBounds.original_binary_work.
