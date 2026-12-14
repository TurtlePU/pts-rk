(** Two existing Horn queries per original declaration suffice to reconstruct
    its actual ContextData. Raw classifiers and pruned readbacks use the SAME
    shared table; no unbounded declaration witness is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import StructuralCodes PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts ReadbackScriptBounds
  NormalizedTypeJudgments NormalizedSourcePackets NormalizedSourceCoverage NormalizedGradeSupport
  NormalizedScopeFields NormalizedFieldStructure NormalizedClassifierFields NormalizedContextDeclarations
  NormalizedProducerFieldBounds NormalizedProducerTables NormalizedHornFieldBounds
  NormalizedHornRules NormalizedHornUniverse NormalizedHornCoverage NormalizedHornCompleteResources
  FiniteHornExecution FiniteHornTables NormalizedBatchExecution.
Module NormalizedContextPlans.
Import ListNotations PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback NormalizationReadbackScripts.NormalizationReadbackScripts
  ReadbackScriptBounds.ReadbackScriptBounds NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedSourcePackets.NormalizedSourcePackets NormalizedSourceCoverage.NormalizedSourceCoverage
  NormalizedGradeSupport.NormalizedGradeSupport NormalizedScopeFields.NormalizedScopeFields
  NormalizedFieldStructure.NormalizedFieldStructure NormalizedClassifierFields.NormalizedClassifierFields
  NormalizedContextDeclarations.NormalizedContextDeclarations
  NormalizedProducerFieldBounds.NormalizedProducerFieldBounds NormalizedProducerTables.NormalizedProducerTables
  NormalizedHornFieldBounds.NormalizedHornFieldBounds NormalizedHornRules.NormalizedHornRules
  NormalizedHornUniverse.NormalizedHornUniverse NormalizedHornCoverage.NormalizedHornCoverage.

Definition accepted L j:=FiniteHornTables.accepts (program (universe (code_budget L)))
  (FiniteHornTables.encode_table (fst (table L))) (label j)=true.
Theorem readback_accepted n (D:Ctx nat n) t T (P:typ D t T) L d v :
  NormalizedProducerFieldBounds.bounded P L->readN t d=Some v->accepted L (ReadNormal t (trim d) v).
Proof.
  intros HP HR;destruct (query_data _ _ _ _ P L HP) as [HF [HK HM]].
  pose proof (typing_root _ _ _ _ P) as Hn;pose proof (subject_fields _ _ _ _ P) as Ht.
  destruct (proj2 supported_literals _ _ _ _ P (grade L) (proj1 HP)) as [_ [HL _]].
  assert (HN:n<=data_bound L) by lia.
  assert (HT:PTSrk.NormalizationComplexity.Bounds.nodes t<=data_bound L) by lia.
  pose proof (readback_derivation n t v d (grade L) (data_bound L) (data_bound L)
    (profile_cap (grade L) (data_bound L)) HN
    (subject_profile _ _ _ _ P (grade L) (data_bound L) (proj1 HP) HT) HL HR) as HC.
  unfold accepted,table;apply bounded_complete;exact HC.
Qed.
Inductive plan : forall {n},Ctx nat n->Ctx nat n->list fact->Prop:=
| empty_plan : plan ε ε []
| extend_plan n (G D:Ctx nat n) A A' a d js : plan G D js->
    plan (G&A) (D&A') (typing D A (𝓤 a)::ReadNormal A d A'::js).
Theorem plan_length n (G D:Ctx nat n) js : plan G D js->length js=2*n.
Proof. intro H;induction H;cbn [length];lia. Qed.
Theorem plan_sound n (G D:Ctx nat n) js : plan G D js->Forall meaning js->inhabited (ContextData G D).
Proof.
  intro HP;induction HP;intro HM;[constructor;constructor|].
  inversion HM as [|x xs HX HXs];subst;inversion HXs as [|y ys HY HYs];subst.
  destruct HX as [P];destruct (IHHP HYs) as [H].
  destruct (extend_context _ _ _ _ _ H P) as [B [db [HC [HR [[PB] [HB]]]]]].
  assert (EB:B=A') by (eapply (proj1 script_unique);[exact HR|exact HY]);subst B.
  constructor;exact HB.
Qed.
Theorem complete L n (G D:Ctx nat n) : declarations (grade L) (field L) (field L) G D ->
  exists js,plan G D js /\ Forall (accepted L) js.
Proof.
  intro H;induction H as [|n G D A A' a d P HD [js [HJ HA]] HP HR].
  - exists [];split;constructor.
  - exists (typing D A (𝓤 a)::ReadNormal A (trim d) A'::js);split.
    + constructor;exact HJ.
    + constructor;[exact (query_accepted _ _ _ _ P L HP)|].
      constructor;[exact (readback_accepted _ _ _ _ P L d A' HP HR)|exact HA].
Qed.
Corollary checked_plan_sound L n (G D:Ctx nat n) js : plan G D js->Forall (accepted L) js->
  inhabited (ContextData G D).
Proof.
  intros HP HA;apply (plan_sound _ _ _ _ HP).
  apply Forall_forall;intros j HJ;apply (proj1 (Forall_forall _ _) HA) in HJ.
  unfold accepted in HJ;apply FiniteHornTables.emitted_exact in HJ.
  apply (NormalizedHornRules.result_sound (universe (code_budget L)));apply FiniteHornExecution.run_exact,HJ.
Qed.
End NormalizedContextPlans.
Print Assumptions NormalizedContextPlans.readback_accepted.
Print Assumptions NormalizedContextPlans.plan_sound.
Print Assumptions NormalizedContextPlans.complete.
Print Assumptions NormalizedContextPlans.checked_plan_sound.
