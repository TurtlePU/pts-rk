(** Auxiliary memory without repeated context-proof payloads. For normal
    subjects the ambient context plus this memory still bounds every field
    of the original auxiliary witness. This is a representation lemma, not
    yet a hereditary-substitution simulation or an original-source bound. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  MemoryPruning MemoryFieldCoverage PositiveNormalizationReadback
  NormalizationReadbackScripts NormalizedTypeJudgments NormalizedTypeStructure
  NormalizedHereditarySubstitution NormalizedTypingMemory NormalizedTypingMemoryUnique
  NormalizedMemoryMetadata NormalizedMemoryFieldAgreement.
Module NormalizedLeanMemory.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedHereditarySubstitution.NormalizedHereditarySubstitution
  NormalizedTypingMemory.NormalizedTypingMemory NormalizedTypingMemoryUnique.NormalizedTypingMemoryUnique
  NormalizedMemoryMetadata.NormalizedMemoryMetadata
  NormalizedMemoryFieldAgreement.NormalizedMemoryFieldAgreement.

Fixpoint lean {n G t T} (P:@typ n G t T):memory n:=
  match P with
  | typ_sort _ i _=>Keep (MSort i) (MSort 0)
  | typ_variable G i _=>Keep (MVar i) (embed (G!!i))
  | typ_product _ _ _ A _ a b PA _ PB=>
      Keep (MPi (lean PA) (lean PB)) (Keep (MSort (Nat.max (S a) b)) (embed A))
  | typ_lambda _ _ _ _ _ _ _ _ PAnn _ PA PB _ Pt=>
      Keep (MLam (lean PAnn) (lean Pt)) (MPi (lean PA) (lean PB))
  | typ_application _ _ _ _ _ _ _ _ _ _ _ Pf Pu PUN PA PB PC _ _ _=>
      Keep (Keep (MApp (lean Pf) (lean Pu)) (lean PUN))
        (Keep (lean PC) (MPi (lean PA) (lean PB)))
  end.

Theorem lean_erasure : forall n (G:Ctx nat n) t T (P:typ G t T),erase (lean P)=t.
Proof.
  assert (H:(forall n (G:Ctx nat n),wf G->True) /\
    (forall n (G:Ctx nat n) t T (P:typ G t T),erase (lean P)=t)).
  { apply judgment_induction;intros;cbn [lean erase];try exact I;congruence. }
  exact (proj2 H).
Qed.

Theorem lean_pruned : forall n (G:Ctx nat n) t T (P:typ G t T),
  MemoryPruning.MemoryPruning.pruning (lean P) (typing_memory P).
Proof.
  assert (H:(forall n (G:Ctx nat n),wf G->True) /\
    (forall n (G:Ctx nat n) t T (P:typ G t T),
      MemoryPruning.MemoryPruning.pruning (lean P) (typing_memory P))).
  { apply judgment_induction;intros;try exact I;cbn [lean typing_memory];
      repeat first [apply MemoryPruning.MemoryPruning.prune_keep
        |apply MemoryPruning.MemoryPruning.prune_drop
        |apply MemoryPruning.MemoryPruning.prune_pi
        |apply MemoryPruning.MemoryPruning.prune_lam
        |apply MemoryPruning.MemoryPruning.prune_app];
      assumption || apply MemoryPruning.MemoryPruning.reflexive. }
  exact (proj2 H).
Qed.

Lemma root_field n (G:Ctx nat n) t T (P:typ G t T) :
  nodes t<=MemoryFieldCoverage.MemoryFieldCoverage.fields (lean P).
Proof.
  pose proof (MemoryFieldCoverage.MemoryFieldCoverage.root_field _ (lean P)) as H.
  rewrite lean_erasure in H;exact H.
Qed.
Lemma type_field n (G:Ctx nat n) t T (P:typ G t T) :
  nodes T<=MemoryFieldCoverage.MemoryFieldCoverage.fields (lean P).
Proof.
  assert (HE:erase (type_payload (lean P))=T).
  { destruct P;cbn [lean type_payload erase];rewrite ?erase_embed,?lean_erasure;reflexivity. }
  pose proof (MemoryFieldCoverage.MemoryFieldCoverage.root_field _ (type_payload (lean P))) as HR.
  rewrite HE in HR;eapply Nat.le_trans;[exact HR|].
  destruct P;cbn [lean type_payload MemoryFieldCoverage.MemoryFieldCoverage.fields];lia.
Qed.

Lemma context_equal n (G:Ctx nat n) (W V:wf G) : context_fields W=context_fields V.
Proof. exact (proj1 (proj2 (proj1 unique _ _ W V))). Qed.

Fixpoint clear_contexts {n} (m:memory n):memory n:=
  match m with
  | Keep (Keep (MSort i) _) p=>Keep (MSort i) (clear_contexts p)
  | Keep (Keep (MVar i) _) p=>Keep (MVar i) (clear_contexts p)
  | MSort i=>MSort i | MVar i=>MVar i
  | MPi A B=>MPi (clear_contexts A) (clear_contexts B)
  | MLam A b=>MLam (clear_contexts A) (clear_contexts b)
  | MApp f u=>MApp (clear_contexts f) (clear_contexts u)
  | Keep t g=>Keep (clear_contexts t) (clear_contexts g)
  end.
Lemma clear_embedded n (t:Term nat n) : clear_contexts (embed t)=embed t.
Proof. induction t;cbn [embed clear_contexts];congruence. Qed.
Lemma clear_outer n (G:Ctx nat n) t T (P:typ G t T) g :
  clear_contexts (Keep (typing_memory P) g)=Keep (clear_contexts (typing_memory P)) (clear_contexts g).
Proof. destruct P;reflexivity. Qed.
Theorem clear_exact : forall n (G:Ctx nat n) t T (P:typ G t T),
  clear_contexts (typing_memory P)=lean P.
Proof.
  assert (H:(forall n (G:Ctx nat n),wf G->True) /\
    (forall n (G:Ctx nat n) t T (P:typ G t T),clear_contexts (typing_memory P)=lean P)).
  { apply judgment_induction;intros;try exact I;cbn [typing_memory lean];
      rewrite ?clear_outer;cbn [clear_contexts];rewrite ?clear_embedded;try congruence.
    destruct t4;cbn [typing_memory clear_contexts] in *;congruence.
  }
  exact (proj2 H).
Qed.
Theorem lean_unique n (G:Ctx nat n) t T U (P:typ G t T) (Q:typ G t U) : lean P=lean Q.
Proof.
  rewrite <-!clear_exact;f_equal;exact (proj1 (proj2 unique _ _ _ _ P _ Q)).
Qed.

Lemma quiet_pruned n (m p:memory n) : MemoryPruning.MemoryPruning.pruning m p ->
  quiet p -> quiet m.
Proof.
  intro H;induction H;intro HQ;cbn [quiet] in *;try tauto.
  destruct HQ as [HF [HU HL]];split;[auto|split;[auto|]].
  rewrite (MemoryPruning.MemoryPruning.erasure _ _ _ H);exact HL.
Qed.
Corollary lean_quiet n (G:Ctx nat n) t T (P:typ G t T) : normalb t=true -> quiet (lean P).
Proof. intro H;exact (quiet_pruned _ _ _ (lean_pruned _ _ _ _ P) (normal_subject_memory _ _ _ _ P H)). Qed.

Theorem complete_fields : forall n (G:Ctx nat n) t T (P:typ G t T),
  normalb t=true -> forall (W:wf G) K,context_fields W<=K ->
  MemoryFieldCoverage.MemoryFieldCoverage.fields (lean P)<=K -> typing_fields P<=K.
Proof.
  assert (H:(forall n (G:Ctx nat n),wf G->True) /\
    (forall n (G:Ctx nat n) t T (P:typ G t T),
      normalb t=true -> forall (W:wf G) K,context_fields W<=K ->
      MemoryFieldCoverage.MemoryFieldCoverage.fields (lean P)<=K -> typing_fields P<=K)).
  { apply judgment_induction.
    - exact I.
    - intros;exact I.
    - intros n G i V IV HN W K HW HM.
      cbn [lean MemoryFieldCoverage.MemoryFieldCoverage.fields typing_fields nodes] in *;
        rewrite (context_equal _ _ V W);lia.
    - intros n G i V IV HN W K HW HM.
      cbn [lean MemoryFieldCoverage.MemoryFieldCoverage.fields] in HM;rewrite embedded_fields in HM.
      cbn [typing_fields nodes];rewrite (context_equal _ _ V W);lia.
    - intros n G Ann B A da a b PAnn IHAnn HR PB IHB HN W K HW HM.
      apply andb_true_iff in HN as [HAnn HB].
      assert (EA:Ann=A) by (eapply normal_read_identity;eassumption);subst A.
      pose proof (root_field _ _ _ _ (typ_product G Ann B Ann da a b PAnn HR PB)) as HRoot.
      cbn [lean MemoryFieldCoverage.MemoryFieldCoverage.fields] in HM.
      assert (HA:typing_fields PAnn<=K) by (apply (IHAnn HAnn W K HW);lia).
      assert (HB':typing_fields PB<=K).
      { apply (IHB HB (wf_extend G Ann a PAnn HAnn) K);[exact HA|lia]. }
      pose proof (root_field _ _ _ _ PAnn);cbn [typing_fields nodes];
        repeat apply Nat.max_lub;try assumption;try lia.
      eapply Nat.le_trans;[exact HRoot|exact HM].
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt HN W K HW HM.
      apply andb_true_iff in HN as [HAnn Ht].
      pose proof (type_normal _ _ _ _ Pt) as HB.
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNA.
      pose proof (root_field _ _ _ _ (typ_lambda G Ann t A B da a b PAnn HR PA PB HNB Pt)) as HRoot.
      pose proof (type_field _ _ _ _ (typ_lambda G Ann t A B da a b PAnn HR PA PB HNB Pt)) as HType.
      cbn [lean MemoryFieldCoverage.MemoryFieldCoverage.fields] in HM.
      assert (HA:typing_fields PA<=K) by (apply (IHA HNA W K HW);lia).
      assert (HAnn':typing_fields PAnn<=K) by (apply (IHAnn HAnn W K HW);lia).
      pose (WN:=wf_extend G A a PA HNA).
      assert (HB':typing_fields PB<=K) by (apply (IHB HNB WN K HA);lia).
      assert (Ht':typing_fields Pt<=K) by (apply (IHt Ht WN K HA);lia).
      cbn [typing_fields];repeat apply Nat.max_lub;try assumption;
        (eapply Nat.le_trans;[eassumption|exact HM]).
    - intros n G f u A B C du U a b dc Pf IHf Pu IHu PUN IHUN PA IHA PB IHB PC IHC HNC HR EC HN W K HW HM.
      change (normalb f && normalb u && negb (isLambda f)=true) in HN.
      repeat rewrite andb_true_iff in HN;destruct HN as [[Hf Hu] HL].
      pose proof (type_normal _ _ _ _ Pu) as HNA.
      pose proof (type_normal _ _ _ _ Pf) as HNAB;apply andb_true_iff in HNAB as [_ HNB].
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNU.
      pose proof (root_field _ _ _ _ (typ_application G f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR EC)) as HRoot.
      pose proof (type_field _ _ _ _ (typ_application G f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR EC)) as HType.
      cbn [lean MemoryFieldCoverage.MemoryFieldCoverage.fields] in HM.
      assert (HA:typing_fields PA<=K) by (apply (IHA HNA W K HW);lia).
      pose (WN:=wf_extend G A a PA HNA).
      assert (HB:typing_fields PB<=K) by (apply (IHB HNB WN K HA);lia).
      assert (HF:typing_fields Pf<=K) by (apply (IHf Hf W K HW);lia).
      assert (HU:typing_fields Pu<=K) by (apply (IHu Hu W K HW);lia).
      assert (HUN:typing_fields PUN<=K) by (apply (IHUN HNU W K HW);lia).
      assert (HC:typing_fields PC<=K) by (apply (IHC HNC W K HW);lia).
      cbn [typing_fields];repeat apply Nat.max_lub;try assumption;
        (eapply Nat.le_trans;[eassumption|exact HM]).
  }
  exact (proj2 H).
Qed.

Corollary complete_max n (G:Ctx nat n) t T (P:typ G t T) (W:wf G) : normalb t=true ->
  typing_fields P<=Nat.max (context_fields W) (MemoryFieldCoverage.MemoryFieldCoverage.fields (lean P)).
Proof. intro HN;apply (complete_fields _ _ _ _ P HN W);lia. Qed.

End NormalizedLeanMemory.
Print Assumptions NormalizedLeanMemory.lean_erasure.
Print Assumptions NormalizedLeanMemory.lean_pruned.
Print Assumptions NormalizedLeanMemory.type_field.
Print Assumptions NormalizedLeanMemory.clear_exact.
Print Assumptions NormalizedLeanMemory.lean_unique.
Print Assumptions NormalizedLeanMemory.lean_quiet.
Print Assumptions NormalizedLeanMemory.complete_fields.
Print Assumptions NormalizedLeanMemory.complete_max.
