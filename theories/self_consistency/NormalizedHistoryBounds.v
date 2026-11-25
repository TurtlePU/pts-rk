(** One original-binary-length bound for measured source serialization and
    checking a complete accepted history plan against one common table.
    The plan is an existence certificate; raw-code selection is not silently
    treated as a measured algorithm. This is not an EA soundness deduction. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes ProofBinaryCodec ExplicitProofChecker
  ExplicitRuleCodes ExplicitTranslationExecution ExplicitTranslationResources
  PositiveNormalizationExecutionTrace PositiveNormalizationExecutionAccounting PositiveNormalizationSourceExecution
  NormalizedSourceReductBounds NormalizedProducerFieldBounds NormalizedProducerTables
  NormalizedConstructionBounds NormalizedTableConstruction NormalizedBatchExecution NormalizedBatchBounds
  NormalizedHistoryPlans SerializedSourceBounds NormalizedAssemblyBounds ElementaryTowerEnvelopes
  BottomSuppliedTower PositiveNormalizationSuppliedTower.
Module NormalizedHistoryBounds.
Import PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
  PositiveNormalizationSourceExecution.PositiveNormalizationSourceExecution
  NormalizedAssemblyBounds.NormalizedAssemblyBounds ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.
Definition base_height L:=128*(L+1)^3+4000.
Definition height L:=128*(L+1)^3+4200.
Lemma field_cap L : NormalizedProducerFieldBounds.field L<=cap 0 (base_height L).
Proof.
  unfold NormalizedProducerFieldBounds.field,cap.
  eapply Nat.le_trans;[apply tower_height_monotone|apply tower_monotone;lia].
  rewrite NormalizedSourceReductBounds.reduct_binary_polynomial;unfold base_height;cbn [Nat.pow];nia.
Qed.
Lemma construction_cap L : NormalizedTableConstruction.total (NormalizedProducerTables.code_budget L)
  <=cap 0 (base_height L).
Proof.
  eapply Nat.le_trans;[apply NormalizedConstructionBounds.construction_total|].
  unfold NormalizedConstructionBounds.resource,cap.
  eapply Nat.le_trans;[apply tower_height_monotone|apply tower_monotone;lia].
  rewrite NormalizedConstructionBounds.height_polynomial;unfold base_height;cbn [Nat.pow];nia.
Qed.
Lemma count_cap F N h : F<=cap 0 h->N<=cap 0 h->(8*F+8)*N<=cap 0 (h+16).
Proof.
  intros HF HN;pose (e:=Product (Sum (Product (Constant 8) (Input 0)) (Constant 8)) (Input 1)).
  pose (v:=fun i=>match i with 0=>F|_=>N end).
  assert (HV:forall i,v i<=cap 0 h) by (intros [|i];assumption).
  pose proof (cap_expression e 0 h v HV ltac:(unfold e;cbn [constants];lia)) as H.
  change ((8*F+8)*N<=cap 0 (h+12)) in H.
  eapply Nat.le_trans;[exact H|apply cap_mono;lia].
Qed.
Lemma joint_bound L N W : N<=cap 0 (base_height L)->W<=cap 0 (base_height L)->
  W+NormalizedBatchExecution.budget (NormalizedProducerTables.code_budget L)
    ((8*NormalizedProducerFieldBounds.field L+8)*N)<=tower (height L) 2.
Proof.
  intros HN HW;pose proof (count_cap _ _ _ (field_cap L) HN) as HQ.
  pose proof (construction_cap L) as HC;pose proof (cap_mono 0 (base_height L) (base_height L+16) ltac:(lia)) as HM.
  pose proof (NormalizedBatchBounds.budget_cap (NormalizedProducerTables.code_budget L)
    ((8*NormalizedProducerFieldBounds.field L+8)*N) 0 (base_height L+16) ltac:(lia) HQ) as HB.
  pose proof (cap_mono 0 (base_height L) (base_height L+16+16) ltac:(lia)) as HS.
  pose proof (cap_linear 0 (base_height L+16+16)) as HT.
  assert (H:W+NormalizedBatchExecution.budget (NormalizedProducerTables.code_budget L)
    ((8*NormalizedProducerFieldBounds.field L+8)*N)<=cap 0 (base_height L+48)) by
    (replace (base_height L+48) with (base_height L+16+16+16) by lia;lia).
  eapply Nat.le_trans;[exact H|];unfold cap.
  change (tower (base_height L+48) (2+126)<=tower (height L) 2).
  eapply Nat.le_trans;[apply absorb_seed|apply tower_height_monotone;unfold base_height,height;lia].
Qed.
Section Closed.
Variable c:code.
Variable HC:ExplicitProofChecker.check c=true.
Variables source A:Term nat 0.
Variable E:ExplicitProofChecker.claim c=ExplicitRuleCodes.encode_judgment (ExplicitRuleCodes.TypingJudgment ε source A).
Let q:=ExplicitTranslationExecution.output c HC 0 ε source A E.
Theorem source_caps p : ProofBinaryCodec.decode p=Some c->
  history_calls (execution (produce_run ε q))<=cap 0 (base_height (ProofBinaryCodec.bitlength p)) /\
  SerializedSourceBounds.work c HC source A E p<=cap 0 (base_height (ProofBinaryCodec.bitlength p)).
Proof.
  intro HD;set (L:=ProofBinaryCodec.bitlength p).
  destruct (ExplicitTranslationResources.binary_resources c HC source A E p HD) as [HR HH].
  pose proof (SerializedSourceBounds.original_binary_work c HC source A E p HD) as HW.
  fold q L in HR,HH;fold L in HW.
  assert (HB:tower (SerializedSourceBounds.height L) 2<=cap 0 (base_height L)).
  { unfold cap;eapply Nat.le_trans;[apply tower_height_monotone|apply tower_monotone;lia].
    unfold SerializedSourceBounds.height,base_height;cbn [Nat.pow];nia. }
  assert (HT:tower (19*(S L)^3+149) 2<=tower (SerializedSourceBounds.height L) 2).
  { apply tower_height_monotone;unfold SerializedSourceBounds.height;replace (S L) with (L+1) by lia;lia. }
  unfold run_resource,main_calls in HR;split;lia.
Qed.
Theorem complete_batch p : ProofBinaryCodec.decode p=Some c->
  let L:=ProofBinaryCodec.bitlength p in let h:=execution (produce_run ε q) in exists js,
  NormalizedHistoryPlans.history_plan h js /\
  fst (NormalizedBatchExecution.batch (NormalizedProducerTables.code_budget L) js)=true /\
  SerializedSourceBounds.work c HC source A E p+
    snd (NormalizedBatchExecution.batch (NormalizedProducerTables.code_budget L) js)<=tower (height L) 2.
Proof.
  intros HD L h;destruct (NormalizedHistoryPlans.batch_exists c HC source A E p HD) as [js [HP [HA HW]]].
  destruct (source_caps p HD) as [HN HS].
  pose proof (joint_bound L _ _ HN HS) as HB.
  exists js;split;[exact HP|];split;[exact HA|].
  eapply Nat.le_trans;[apply Nat.add_le_mono_l;exact HW|exact HB].
Qed.
Corollary supplied_batch p B : ProofBinaryCodec.decode p=Some c->ExplicitProofChecker.bottom_claim c=true->
  tower (p/2) 2<=B->let L:=ProofBinaryCodec.bitlength p in exists js,
  NormalizedHistoryPlans.history_plan (execution (produce_run ε q)) js /\
  fst (NormalizedBatchExecution.batch (NormalizedProducerTables.code_budget L) js)=true /\
  SerializedSourceBounds.work c HC source A E p+
    snd (NormalizedBatchExecution.batch (NormalizedProducerTables.code_budget L) js)<=B.
Proof.
  intros HD HC' HB L;destruct (complete_batch p HD) as [js [HP [HA HW]]].
  pose proof (BottomSuppliedTower.supplied p c B HD HC' HB) as HS.
  assert (HH:tower (height L) 2<=tower (BottomSuppliedTower.height L) 2).
  { apply tower_height_monotone;unfold height,BottomSuppliedTower.height,
      PositiveNormalizationSuppliedTower.cubic_height;cbn [Nat.pow];nia. }
  exists js;split;[exact HP|];split;[exact HA|];fold L in HW,HS;lia.
Qed.
End Closed.
End NormalizedHistoryBounds.
Print Assumptions NormalizedHistoryBounds.joint_bound.
Print Assumptions NormalizedHistoryBounds.complete_batch.
Print Assumptions NormalizedHistoryBounds.supplied_batch.
