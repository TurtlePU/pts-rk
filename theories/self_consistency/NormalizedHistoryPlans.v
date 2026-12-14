(** A single bounded batch covers the actual complete producer history.
    Context declarations and classifiers are included in each record's plan.
    This is a finite existence bound; it does not charge an unimplemented
    algorithm for selecting the plans from a raw proof code. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ProofBinaryCodec
  ExplicitProofChecker ExplicitRuleCodes ExplicitTranslationExecution
  PositiveNormalizationExecutionTrace PositiveNormalizationSourceExecution
  NormalizedHornRules NormalizedContextPlans NormalizedProducerPlans NormalizedProducerFieldBounds
  NormalizedProducerTables NormalizedBatchExecution FiniteHornTables
  WorkerHistoryCoverage ProducerHistoryCoverage.
Module NormalizedHistoryPlans.
Import ListNotations PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationSourceExecution.PositiveNormalizationSourceExecution
  NormalizedHornRules.NormalizedHornRules NormalizedContextPlans.NormalizedContextPlans
  NormalizedProducerPlans.NormalizedProducerPlans NormalizedProducerFieldBounds.NormalizedProducerFieldBounds
  WorkerHistoryCoverage.WorkerHistoryCoverage ProducerHistoryCoverage.ProducerHistoryCoverage.

Inductive history_plan : history->list fact->Prop:=
| history_queries k fs cs js jss : record_plan k fs js->Forall2 history_plan cs jss->
    history_plan (Call k fs cs) (js++concat jss).
Definition child_calls cs:=fold_right (fun h n=>history_calls h+n) 0 cs.
Lemma calls_eq k fs cs : history_calls (Call k fs cs)=S (child_calls cs).
Proof. cbn [history_calls child_calls];f_equal;induction cs;cbn [fold_right];congruence. Qed.
Lemma collect L K cs : Forall (fun h=>exists js,history_plan h js /\
  Forall (accepted L) js /\ length js<=K*history_calls h) cs ->
  exists jss,Forall2 history_plan cs jss /\ Forall (accepted L) (concat jss) /\
    length (concat jss)<=K*child_calls cs.
Proof.
  intro H;induction H as [|h cs [js [HP [HA HL]]] HC [jss [HJ [HB HM]]]].
  - exists [];split;[apply Forall2_nil|];split;[constructor|cbn [concat length child_calls fold_right];lia].
  - exists (js::jss);split;[constructor;assumption|];cbn [concat].
    split;[apply Forall_app;tauto|rewrite length_app;unfold child_calls in *;cbn [fold_right];nia].
Qed.
Section Closed.
Variable c:code.
Variable HC:ExplicitProofChecker.check c=true.
Variables source A:Term nat 0.
Variable E:ExplicitProofChecker.claim c=ExplicitRuleCodes.encode_judgment (ExplicitRuleCodes.TypingJudgment ε source A).
Let q:=ExplicitTranslationExecution.output c HC 0 ε source A E.
Theorem covered_plan p h : ProofBinaryCodec.decode p=Some c->
  covered ε (NativeProofCodes.NativeProofCodes.subject q) h ->
  exists js,history_plan h js /\ Forall (accepted (ProofBinaryCodec.bitlength p)) js /\
    length js<=(8*field (ProofBinaryCodec.bitlength p)+8)*history_calls h.
Proof.
  intro HD;revert h;apply (PositiveNormalizationExecutionTrace.history_induction
    (fun h=>covered ε (NativeProofCodes.NativeProofCodes.subject q) h ->
      exists js,history_plan h js /\ Forall (accepted (ProofBinaryCodec.bitlength p)) js /\
      length js<=(8*field (ProofBinaryCodec.bitlength p)+8)*history_calls h)).
  intros k fs cs IH HCv.
  inversion HCv as [k' fs' cs' HR HH];subst.
  destruct (record_queries c HC source A E p k fs HD HR) as [js [HP [HA HL]]].
  assert (HE:Forall (fun h=>exists js,history_plan h js /\
    Forall (accepted (ProofBinaryCodec.bitlength p)) js /\
    length js<=(8*field (ProofBinaryCodec.bitlength p)+8)*history_calls h) cs).
  { apply Forall_forall;intros h Hh;apply (proj1 (Forall_forall _ _) IH h Hh).
    exact (proj1 (Forall_forall _ _) HH h Hh). }
  destruct (collect _ _ cs HE) as [jss [HJ [HB HM]]].
  exists (js++concat jss);split;[constructor;assumption|].
  split;[apply Forall_app;tauto|rewrite length_app,calls_eq;nia].
Qed.
Theorem batch_exists p : ProofBinaryCodec.decode p=Some c->
  let L:=ProofBinaryCodec.bitlength p in let h:=execution (produce_run ε q) in
  exists js,history_plan h js /\
    fst (NormalizedBatchExecution.batch (NormalizedProducerTables.code_budget L) js)=true /\
    snd (NormalizedBatchExecution.batch (NormalizedProducerTables.code_budget L) js)<=
      NormalizedBatchExecution.budget (NormalizedProducerTables.code_budget L)
        ((8*field L+8)*history_calls h).
Proof.
  intros HD L h.
  assert (HH:covered ε (NativeProofCodes.NativeProofCodes.subject q) h).
  { apply source_history_covered;exact (proj1 (ExplicitTranslationExecution.output_checked c HC 0 ε source A E)). }
  destruct (covered_plan p h HD HH) as [js [HP [HA HL]]].
  assert (HB:fst (NormalizedBatchExecution.batch (NormalizedProducerTables.code_budget L) js)=true).
  { apply NormalizedBatchExecution.batch_value,Forall_forall;intros j HJ.
    apply FiniteHornTables.emitted_exact;exact (proj1 (Forall_forall _ _) HA j HJ). }
  exists js;split;[exact HP|];split;[exact HB|].
  pose proof (NormalizedBatchExecution.accepted_batch_work _ _ HB) as HW.
  unfold NormalizedBatchExecution.budget in *;fold L in HL;nia.
Qed.
End Closed.
End NormalizedHistoryPlans.
Print Assumptions NormalizedHistoryPlans.covered_plan.
Print Assumptions NormalizedHistoryPlans.batch_exists.
