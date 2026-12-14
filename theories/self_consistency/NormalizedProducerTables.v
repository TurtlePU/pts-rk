(** One finite table, determined only by original binary length, covers all
    actual producer queries and their normal-type classifiers. Its code and
    saturation work have polynomial tower height. Enumeration work is separate. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes ProofBinaryCodec
  NativeProofCodes ExplicitCompilerPayloadCache PositiveNormalizationMemory
  NormalizedTypeJudgments NormalizedTypingMemory NormalizedScopeFields NormalizedScopeStructure
  NormalizedSourcePackets NormalizedGradeSupport NormalizedLiteralSupport NormalizedClassifierFields
  NormalizedSourceReductBounds NormalizedProducerFieldBounds NormalizedAssemblyBounds
  NormalizedHornCompleteResources NormalizedHornRules NormalizedHornUniverse NormalizedHornProgramBounds
  NormalizedReadbackTableResources FiniteHornTables FiniteHornExecution ElementaryTowerEnvelopes
  WorkerReachability.
Module NormalizedProducerTables.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedScopeFields.NormalizedScopeFields NormalizedScopeStructure.NormalizedScopeStructure
  NormalizedSourcePackets.NormalizedSourcePackets NormalizedGradeSupport.NormalizedGradeSupport
  NormalizedLiteralSupport.NormalizedLiteralSupport NormalizedClassifierFields.NormalizedClassifierFields
  NormalizedSourceReductBounds.NormalizedSourceReductBounds
  NormalizedProducerFieldBounds.NormalizedProducerFieldBounds NormalizedAssemblyBounds.NormalizedAssemblyBounds
  NormalizedHornCompleteResources.NormalizedHornCompleteResources NormalizedHornRules.NormalizedHornRules
  NormalizedHornUniverse.NormalizedHornUniverse NormalizedHornProgramBounds.NormalizedHornProgramBounds
  NormalizedReadbackTableResources.NormalizedReadbackTableResources
  ElementaryTowerEnvelopes.ElementaryTowerEnvelopes WorkerReachability.WorkerReachability.

Definition data_height L:=reduct_binary_height L+grade L+280.
Definition data_bound L:=cap (grade L) (data_height L).
Definition code_budget L:=field_code_budget (grade L) (data_bound L) (data_bound L).
Definition table L:=FiniteHornExecution.run (program (universe (code_budget L))).
Definition height L:=reduct_binary_height L+3*grade L+1000.
Definition resource L:=tower (height L) 2.
Lemma height_polynomial L:height L=12*L*L+1323*L+1165.
Proof. unfold height,grade;rewrite reduct_binary_polynomial;nia. Qed.
Lemma field_cap L:field L<=cap (grade L) (reduct_binary_height L).
Proof. unfold field,cap;apply tower_monotone;lia. Qed.
Lemma data_initial L:cap (grade L) (reduct_binary_height L)<=data_bound L.
Proof. apply cap_mono;unfold data_height;lia. Qed.

Theorem query_data n (G:Ctx nat n) t T (P:typ G t T) L:bounded P L ->
  typing_fields P<=data_bound L /\ typing_scopes P<=data_bound L /\
  memory_nodes (typing_memory P)<=cap (grade L) (reduct_binary_height L+grade L+264).
Proof.
  intros [HP [HF HK]];pose proof (field_cap L);pose proof (data_initial L).
  split;[lia|];split;[lia|];apply reassemble;assumption||lia.
Qed.
Theorem classifier_data n (G:Ctx nat n) t T (P:typ G t T) r (Q:typ G T (𝓤 r)) L:
  bounded P L ->typ_supported (grade L) Q /\
  typing_fields Q<=data_bound L /\ typing_scopes Q<=data_bound L.
Proof.
  intro HP;destruct (query_data _ _ _ _ P L HP) as [HF [HK HM]].
  destruct HP as [HP [HF0 HK0]].
  pose proof (field_cap L);pose proof (typing_root _ _ _ _ P).
  pose proof (cap_mono (grade L) (reduct_binary_height L)
    (reduct_binary_height L+grade L+264) ltac:(lia)).
  pose proof (classifier_fields _ _ _ _ P _ Q).
  pose proof (classifier_scopes _ _ _ _ P _ Q).
  pose proof (cap_linear (grade L) (reduct_binary_height L+grade L+264)) as HL.
  replace (reduct_binary_height L+grade L+264+16) with (data_height L) in HL by (unfold data_height;lia).
  fold (data_bound L) in HL.
  split;[apply (classifier_support _ _ _ _ P),HP|];split;lia.
Qed.
Theorem query_accepted n (G:Ctx nat n) t T (P:typ G t T) L:bounded P L ->
  FiniteHornTables.accepts (program (universe (code_budget L)))
    (FiniteHornTables.encode_table (fst (table L))) (label (typing G t T))=true.
Proof.
  intro HP;destruct (query_data _ _ _ _ P L HP) as [HF [HK HM]].
  exact (actual_table _ _ _ _ P (grade L) (data_bound L) (data_bound L) (proj1 HP) HK HF).
Qed.
Theorem classifier_accepted n (G:Ctx nat n) t T (P:typ G t T) r (Q:typ G T (𝓤 r)) L:bounded P L ->
  FiniteHornTables.accepts (program (universe (code_budget L)))
    (FiniteHornTables.encode_table (fst (table L))) (label (typing G T (𝓤 r)))=true.
Proof.
  intro HP;destruct (classifier_data _ _ _ _ P _ Q L HP) as [HQ [HF HK]].
  exact (actual_table _ _ _ _ Q (grade L) (data_bound L) (data_bound L) HQ HK HF).
Qed.

Lemma code_cap L:code_budget L<=cap (grade L) (data_height L+grade L+145).
Proof.
  pose proof (cap_seed (grade L) (data_height L)) as HS.
  fold (data_bound L) in HS.
  pose proof (code_tower (grade L) (data_bound L) (data_bound L)
    (data_height L) (grade L+128) ltac:(lia) ltac:(change (grade L<=data_bound L);lia)
    (Nat.le_refl _) (Nat.le_refl _)) as H.
  eapply Nat.le_trans;[exact H|];unfold cap.
  replace (grade L+128+36) with ((grade L+128)+36) by lia.
  replace (data_height L+grade L+145) with ((data_height L+S (grade L)+108)+36) by lia.
  apply absorb_seed.
Qed.
Lemma total_cap F R h:F<=cap R h ->total F<=cap R (h+256).
Proof.
  intro HF.
  assert (HC:constants (total_expression (Input 0))<=R+128).
  { eapply Nat.le_trans with (m:=128);[vm_compute;lia|lia]. }
  pose proof (cap_expression (total_expression (Input 0)) R h (fun _=>F) (fun _=>HF) HC) as HB.
  change (total F<=cap R (h+4*depth (total_expression (Input 0)))) in HB.
  eapply Nat.le_trans;[exact HB|];apply cap_mono.
  assert (HD:depth (total_expression (Input 0))<=64) by (vm_compute;lia);lia.
Qed.
Theorem resources L:code_budget L+
  code_size (FiniteHornTables.encode_table (fst (table L)))+snd (table L)<=resource L.
Proof.
  pose proof (table_code_bound (code_budget L)) as HC.
  pose proof (saturation_work (code_budget L)) as HW.
  assert (HT:code_budget L+code_size (FiniteHornTables.encode_table (fst (table L)))+
    snd (table L)<=total (code_budget L)) by (unfold table,total;lia).
  pose proof (total_cap (code_budget L) (grade L) (data_height L+grade L+145) (code_cap L)) as HB.
  assert (HM:cap (grade L) (data_height L+grade L+145+256)<=
    cap (grade L) (reduct_binary_height L+2*grade L+681)) by
    (apply cap_mono;unfold data_height;lia).
  eapply Nat.le_trans;[exact HT|];eapply Nat.le_trans;[exact HB|];eapply Nat.le_trans;[exact HM|].
  unfold cap,resource,height.
  replace (grade L+128) with (2+(grade L+126)) by lia.
  eapply Nat.le_trans;[apply absorb_seed|apply tower_height_monotone;lia].
Qed.
Theorem actual_memories n (G:Ctx nat n) t T (P:typ G t T) r (Q:typ G T (𝓤 r)) L:
  bounded P L ->memory_nodes (typing_memory P)<=resource L /\ memory_nodes (typing_memory Q)<=resource L.
Proof.
  intro HP;destruct (query_data _ _ _ _ P L HP) as [HF [HK HM]].
  destruct (classifier_data _ _ _ _ P _ Q L HP) as [HQ [HQF HQK]].
  pose proof (reassemble _ _ _ _ Q (grade L) (data_height L) HQ HQK HQF) as HQM.
  assert (HCap:cap (grade L) (data_height L+grade L+264)<=resource L).
  { unfold cap,resource,height,data_height.
    replace (grade L+128) with (2+(grade L+126)) by lia.
    eapply Nat.le_trans;[apply absorb_seed|apply tower_height_monotone;lia]. }
  pose proof (cap_mono (grade L) (reduct_binary_height L+grade L+264)
    (data_height L+grade L+264) ltac:(unfold data_height;lia));split;lia.
Qed.

Corollary binary_ready_table p c HC source A E n (F:Ctx nat n) t:
  ProofBinaryCodec.decode p=Some c ->located ε (NativeProofCodes.NativeProofCodes.subject
    (ExplicitCompilerPayloadCache.ExplicitCompilerPayloadCache.ready_translation c HC source A E)) F t ->
  let L:=ProofBinaryCodec.bitlength p in exists D U (H:ContextData F D) (P:typ D t U),
    FiniteHornTables.accepts (program (universe (code_budget L)))
      (FiniteHornTables.encode_table (fst (table L))) (label (typing D t U))=true /\
    (forall r (Q:typ D U (𝓤 r)),
      FiniteHornTables.accepts (program (universe (code_budget L)))
        (FiniteHornTables.encode_table (fst (table L))) (label (typing D U (𝓤 r)))=true /\
      memory_nodes (typing_memory P)<=resource L /\ memory_nodes (typing_memory Q)<=resource L).
Proof.
  intros HD HR L;destruct (binary_ready_query p c HC source A E n F t HD HR) as [D [U [H [P HP]]]].
  exists D,U,H,P;split;[exact (query_accepted _ _ _ _ P L HP)|].
  intros r Q;split;[exact (classifier_accepted _ _ _ _ P _ Q L HP)|exact (actual_memories _ _ _ _ P _ Q L HP)].
Qed.
End NormalizedProducerTables.
Print Assumptions NormalizedProducerTables.classifier_data.
Print Assumptions NormalizedProducerTables.resources.
Print Assumptions NormalizedProducerTables.actual_memories.
Print Assumptions NormalizedProducerTables.binary_ready_table.
