(** The memory field maximum equals the auxiliary derivation's field
    maximum exactly. Normal-subject memory descendants therefore preserve
    that same budget, including all classifier and context fields. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Greedy.
From PTSrk.SelfConsistency Require Import NormalizedTypeJudgments NormalizedTypingMemory
  NormalizedClassifierFields NormalizedMemoryMetadata PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction MemoryFieldCoverage.
Module NormalizedMemoryFieldAgreement.
Import NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedClassifierFields.NormalizedClassifierFields NormalizedMemoryMetadata.NormalizedMemoryMetadata
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction MemoryFieldCoverage.MemoryFieldCoverage.

Lemma renamed_fields k (m:memory k) : forall n rho,
  fields (@memory_rename k n rho m)=fields m.
Proof.
  induction m;intros target rho;cbn [memory_rename fields erase nodes];
    rewrite ?erase_rename,?nodes_rename,?IHm1,?IHm2;reflexivity.
Qed.
Lemma embedded_fields n (t:Term nat n) : fields (embed t)=nodes t.
Proof.
  induction t;cbn [embed fields erase nodes];rewrite ?erase_embed;cbn [nodes];
    rewrite ?IHt1,?IHt2;lia.
Qed.
Lemma positive n (G:Ctx nat n) t T (P:typ G t T) : 1<=typing_fields P.
Proof. pose proof (subject_fields _ _ _ _ P);pose proof (nodes_positive t);lia. Qed.

Ltac max_le := first [reflexivity|assumption|
  match goal with
  | |- Nat.max _ _<=_ => apply Nat.max_lub;max_le
  | |- _<=Nat.max ?x ?y => first
    [eapply Nat.le_trans with (m:=x);[max_le|apply Nat.le_max_l]
    |eapply Nat.le_trans with (m:=y);[max_le|apply Nat.le_max_r]]
  end|lia].

Theorem exact_fields :
  (forall n (G:Ctx nat n) (W:wf G),fields (context_memory W)=context_fields W) /\
  (forall n (G:Ctx nat n) t T (P:typ G t T),fields (typing_memory P)=typing_fields P).
Proof.
  apply judgment_induction.
  - reflexivity.
  - intros n G A a PA IH HA;cbn [context_memory context_fields fields];unfold memory_shift.
    rewrite renamed_fields,IH;pose proof (positive _ _ _ _ PA);lia.
  - intros;cbn [typing_memory typing_fields fields erase nodes];lia.
  - intros;cbn [typing_memory typing_fields fields erase nodes];rewrite embedded_fields;lia.
  - intros;cbn [typing_memory typing_fields fields];rewrite embedded_fields;
      cbn [erase];rewrite !(proj2 memory_erasure);cbn [nodes];lia.
  - intros;cbn [typing_memory typing_fields fields erase];rewrite !(proj2 memory_erasure);cbn [nodes];lia.
  - intros n G f u A B C du U a b dc Pf IHf Pu IHu PUN IHUN PA IHA PB IHB PC IHC HNC HR EC.
    pose proof (type_fields _ _ _ _ Pf);pose proof (subject_fields _ _ _ _ PC).
    cbn [typing_memory typing_fields fields erase];rewrite !(proj2 memory_erasure);
      rewrite IHf,IHu,IHUN,IHA,IHB,IHC;cbn [nodes] in *;apply Nat.le_antisymm;max_le.
Qed.

Corollary normal_descendant_fields n (G:Ctx nat n) t T (P:typ G t T) m :
  normalb t=true -> memory_reduces n (typing_memory P) m -> fields m=typing_fields P.
Proof. intros HN HR;rewrite (normal_subject_fields _ _ _ _ P m HN HR);apply (proj2 exact_fields). Qed.
End NormalizedMemoryFieldAgreement.
Print Assumptions NormalizedMemoryFieldAgreement.exact_fields.
Print Assumptions NormalizedMemoryFieldAgreement.normal_descendant_fields.
