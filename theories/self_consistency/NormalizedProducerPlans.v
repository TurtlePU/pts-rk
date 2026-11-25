(** Finite query plans for literal producer records. Each subject needs its
    original context declarations, its typing fact and its type classifier.
    Plans are finite existence certificates; this module does not identify
    their existence with an algorithm for constructing them. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ProofBinaryCodec NativeProofCodes
  ExplicitProofChecker ExplicitRuleCodes ExplicitTranslationExecution
  PositiveNormalizationExecutionTrace PositiveNormalizationExecution PositiveNormalizationSourceExecution
  NormalizedTypeJudgments NormalizedTypeClassifier NormalizedSourcePackets NormalizedScopeFields
  NormalizedProducerFieldBounds NormalizedProducerTables NormalizedContextPlans NormalizedTranslationContexts
  NormalizedHornRules WorkerReachability WorkerHistoryCoverage.
Module NormalizedProducerPlans.
Import ListNotations NativeProofCodes.NativeProofCodes
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecution.PositiveNormalizationExecution
  PositiveNormalizationSourceExecution.PositiveNormalizationSourceExecution
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedSourcePackets.NormalizedSourcePackets
  NormalizedScopeFields.NormalizedScopeFields NormalizedProducerFieldBounds.NormalizedProducerFieldBounds
  NormalizedContextPlans.NormalizedContextPlans NormalizedHornRules.NormalizedHornRules
  WorkerReachability.WorkerReachability WorkerHistoryCoverage.WorkerHistoryCoverage.

Inductive subject_plan {n} (G:Ctx nat n) (t:Term nat n) : list fact->Prop:=
| subject_queries D T r js : plan G D js ->
    subject_plan G t (typing D t T::typing D T (𝓤 r)::js).
Theorem subject_length n (G:Ctx nat n) t js : subject_plan G t js->length js=2*n+2.
Proof. intro H;destruct H;cbn [length];pose proof (plan_length _ _ _ _ H);lia. Qed.
Theorem subject_sound n (G:Ctx nat n) t js : subject_plan G t js->Forall meaning js->
  exists D T r,inhabited (ContextData G D) /\ inhabited (typ D t T) /\ inhabited (typ D T (𝓤 r)).
Proof.
  intros HP HM;destruct HP as [D T r js HP].
  inversion HM as [|j xs HA HB];subst;inversion HB as [|j xs HT HX];subst.
  exists D,T,r;split;[eapply plan_sound;eassumption|];tauto.
Qed.

Inductive record_plan : call_kind->list code->list fact->Prop:=
| application_plan stage n (G:Ctx nat n) f u d du out extra js:
    subject_plan G (app f u) js ->record_plan AppCall
      (fields stage 0 n (encode_term f) d (encode_term u) du out extra) js
| substitution_plan kind stage m n (G:Ctx nat (S m+n)) t u d du out extra a b c e:
    kind<>AppCall ->subject_plan G t a ->subject_plan (G ◁ⁱ u) (t ◁ᵢ u) b ->
    subject_plan (@shrink nat (S m) n G) u c ->
    subject_plan (@shrink nat (S m) n G) (@squeeze nat m n G) e ->record_plan kind
      (fields stage m n (encode_term t) d (encode_term u) du out extra) (a++b++c++e)
| source_plan n (G:Ctx nat n) p out extra js:
    subject_plan G (subject p) js ->record_plan NormalCall (source_fields G p out extra) js.

Section Closed.
Variable c:code.
Variable HC:ExplicitProofChecker.check c=true.
Variables source A:Term nat 0.
Variable E:ExplicitProofChecker.claim c=ExplicitRuleCodes.encode_judgment (ExplicitRuleCodes.TypingJudgment ε source A).
Let q:=ExplicitTranslationExecution.output c HC 0 ε source A E.
Theorem query_plan p n (G:Ctx nat n) t : ProofBinaryCodec.decode p=Some c->
  located ε (subject q) G t->exists js,subject_plan G t js /\
    Forall (accepted (ProofBinaryCodec.bitlength p)) js /\
    length js<=2*field (ProofBinaryCodec.bitlength p)+2.
Proof.
  intros HD HR;set (L:=ProofBinaryCodec.bitlength p).
  destruct (NormalizedTranslationContexts.query_declarations c HC source A E p n G t HD HR)
    as [D [T [H [P [HDs HP]]]]].
  destruct (NormalizedContextPlans.complete L n G D HDs) as [js [HJ HA]].
  destruct (NormalizedTypeClassifier.classifier _ _ _ _ P) as [r Q].
  exists (typing D t T::typing D T (𝓤 r)::js);split;[constructor;exact HJ|].
  split.
  - constructor;[exact (NormalizedProducerTables.query_accepted _ _ _ _ P L HP)|].
    constructor;[exact (NormalizedProducerTables.classifier_accepted _ _ _ _ P r Q L HP)|exact HA].
  - pose proof (plan_length _ _ _ _ HJ);pose proof (typing_root _ _ _ _ P).
    destruct HP as [_ [_ HB]];cbn [length];fold L in HB |- *;lia.
Qed.
Theorem record_queries p kind fs : ProofBinaryCodec.decode p=Some c->
  located_record ε (subject q) kind fs->exists js,record_plan kind fs js /\
    Forall (accepted (ProofBinaryCodec.bitlength p)) js /\
    length js<=8*field (ProofBinaryCodec.bitlength p)+8.
Proof.
  intros HD HR;destruct HR.
  - destruct (query_plan p _ _ _ HD H) as [js [HJ [HA HL]]].
    exists js;split;[eapply application_plan;exact HJ|];split;[exact HA|lia].
  - destruct H0 as [HT [HS [HU HA]]].
    destruct (query_plan p _ _ _ HD HT) as [a [PA [AA LA]]].
    destruct (query_plan p _ _ _ HD HS) as [b [PB [AB LB]]].
    destruct (query_plan p _ _ _ HD HU) as [c' [PC [AC LC]]].
    destruct (query_plan p _ _ _ HD HA) as [e [PE [AE LE]]].
    exists (a++b++c'++e);split;[eapply substitution_plan;eassumption|].
    split;[repeat rewrite Forall_app;tauto|repeat rewrite length_app;lia].
  - destruct (query_plan p _ _ _ HD H) as [js [HJ [HA HL]]].
    exists js;split;[eapply source_plan;exact HJ|];split;[exact HA|lia].
Qed.
End Closed.
End NormalizedProducerPlans.
Print Assumptions NormalizedProducerPlans.subject_sound.
Print Assumptions NormalizedProducerPlans.query_plan.
Print Assumptions NormalizedProducerPlans.record_queries.
