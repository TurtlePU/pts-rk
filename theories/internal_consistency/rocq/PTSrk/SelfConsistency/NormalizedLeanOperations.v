(** Canonical normal auxiliary memories and their literal renaming laws.
    Canonicalization is one administrative pass, not a proof-size-dependent
    normalization bound. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemorySubstitution PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds MemoryFieldCoverage MemoryNormalCoverage
  NormalizedTypeJudgments NormalizedTypeRenaming NormalizedMemoryMetadata
  NormalizedMemorySafety NormalizedMemoryDescent NormalizedTypingMemory
  NormalizedLeanMemory NormalizedLeanRenaming NormalizedLeanSafety.
Module NormalizedLeanOperations.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemorySubstitution.PositiveNormalizationMemorySubstitution
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  MemoryFieldCoverage.MemoryFieldCoverage MemoryNormalCoverage.MemoryNormalCoverage
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeRenaming.NormalizedTypeRenaming
  NormalizedMemoryMetadata.NormalizedMemoryMetadata NormalizedMemorySafety.NormalizedMemorySafety
  NormalizedMemoryDescent.NormalizedMemoryDescent NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedLeanMemory.NormalizedLeanMemory NormalizedLeanRenaming.NormalizedLeanRenaming
  NormalizedLeanSafety.NormalizedLeanSafety.

Lemma apply_rename n (f:memory n) : forall m rho u,
  memory_rename rho (memory_apply f u)=
  memory_apply (@memory_rename n m rho f) (memory_rename rho u).
Proof.
  induction f;intros;cbn [memory_apply memory_rename];try reflexivity.
  - rewrite memory_rename_subst;reflexivity.
  - rewrite IHf1;reflexivity.
Qed.
Lemma pass_rename n (t:memory n) : forall m rho,
  memory_pass (@memory_rename n m rho t)=memory_rename rho (memory_pass t).
Proof.
  induction t;intros;cbn [memory_pass memory_rename];
    rewrite ?IHt1,?IHt2,?apply_rename;reflexivity.
Qed.
Lemma rounds_rename k n (t:memory n) : forall m rho,
  memory_rounds k (@memory_rename n m rho t)=memory_rename rho (memory_rounds k t).
Proof. revert t;induction k;intros;cbn [memory_rounds];[reflexivity|rewrite pass_rename,IHk;reflexivity]. Qed.
Lemma head_rename n (t:memory n) m rho :
  memory_head_plain (@memory_rename n m rho t)=memory_head_plain t.
Proof. destruct t;reflexivity. Qed.
Lemma normal_rename_memory n (t:memory n) : forall m rho,
  memory_normal (@memory_rename n m rho t)=memory_normal t.
Proof.
  induction t;intros;cbn [memory_rename memory_normal];
    rewrite ?IHt1,?IHt2,?head_rename;reflexivity.
Qed.
Lemma normal_quiet n (t:memory n) : memory_normal t=true -> quiet t.
Proof.
  induction t;intro H;cbn [memory_normal] in H;cbn [quiet];
    repeat rewrite andb_true_iff in H;try tauto.
  destruct H as [[HF HU] HL];split;[auto|split;[auto|]].
  destruct t1;cbn [memory_head_plain erase isLambda] in *;auto;discriminate.
Qed.
Lemma embedded_normal n (t:Term nat n) : memory_normal (embed t)=normalb t.
Proof.
  induction t;cbn [embed memory_normal normalb];rewrite ?IHt1,?IHt2;try reflexivity.
  destruct t1;reflexivity.
Qed.
Lemma normal_pass n (t:memory n) : memory_normal t=true -> memory_pass t=t.
Proof. intro H;symmetry;exact (normal_reduces_equal _ _ _ H (pass_reduces _ _)). Qed.
Lemma normal_rounds n (t:memory n) k : memory_normal t=true -> memory_rounds k t=t.
Proof. intro H;symmetry;exact (normal_reduces_equal _ _ _ H (memory_rounds_reduces _ _ _)). Qed.
Lemma rounds_pi k n (A:memory n) B :
  memory_rounds k (MPi A B)=MPi (memory_rounds k A) (memory_rounds k B).
Proof. revert A B;induction k;intros;cbn [memory_rounds memory_pass];auto. Qed.
Lemma rounds_lam k n (A:memory n) b :
  memory_rounds k (MLam A b)=MLam (memory_rounds k A) (memory_rounds k b).
Proof. revert A b;induction k;intros;cbn [memory_rounds memory_pass];auto. Qed.

Lemma pass_same_allowance n (t:memory n) G R : Safe t G R -> Safe (memory_pass t) G R.
Proof. intro H;apply pass_safe;apply (safe_mono _ _ _ R (S R));[lia|exact H]. Qed.
Lemma rounds_same_allowance k n (t:memory n) G R : Safe t G R -> Safe (memory_rounds k t) G R.
Proof. revert t;induction k;intros;cbn [memory_rounds];auto using pass_same_allowance. Qed.
Lemma normal_result_zero k n (t:memory n) G R : Safe t G R ->
  memory_normal (memory_rounds k t)=true -> Safe (memory_rounds k t) G 0.
Proof.
  intros HS HN;apply (quiet_zero _ _ (normal_quiet _ _ HN) G R),rounds_same_allowance,HS.
Qed.

Definition canonical {n G t T} (P:@typ n G t T):memory n:=memory_pass (lean P).
Theorem canonical_normal n (G:Ctx nat n) t T (P:typ G t T) :
  normalb t=true -> memory_normal (canonical P)=true.
Proof. intro H;apply quiet_pass_normal,lean_quiet,H. Qed.
Theorem canonical_erasure n (G:Ctx nat n) t T (P:typ G t T) :
  normalb t=true -> erase (canonical P)=t.
Proof.
  intro H;unfold canonical;rewrite erase_pass,lean_erasure;apply normal_greedy,H.
Qed.
Theorem canonical_fields n (G:Ctx nat n) t T (P:typ G t T) :
  normalb t=true -> fields (canonical P)=fields (lean P).
Proof. intro H;apply quiet_pass_fields,lean_quiet,H. Qed.
Theorem canonical_safe n (G:Ctx nat n) t T (P:typ G t T) :
  normalb t=true -> Safe (canonical P) G 0.
Proof. intro H;apply pass_same_allowance,lean_zero,H. Qed.
Theorem canonical_unique n (G:Ctx nat n) t T U (P:typ G t T) (Q:typ G t U) :
  canonical P=canonical Q.
Proof. unfold canonical;rewrite (lean_unique _ _ _ _ _ P Q);reflexivity. Qed.
Theorem canonical_complete n (G:Ctx nat n) t T (P:typ G t T) (W:wf G) K :
  normalb t=true -> context_fields W<=K -> fields (canonical P)<=K -> typing_fields P<=K.
Proof. intros H HW HM;rewrite canonical_fields in HM by exact H;exact (complete_fields _ _ _ _ P H W K HW HM). Qed.
Theorem canonical_weakened n (G:Ctx nat n) t T (P:typ G t T) A a (PA:typ G A (𝓤 a)) HA :
  normalb t=true -> canonical (weakened _ _ _ _ P _ _ PA HA)=memory_shift (canonical P).
Proof. intro H;unfold canonical;rewrite weakened_actual by exact H;apply pass_rename. Qed.

End NormalizedLeanOperations.
Print Assumptions NormalizedLeanOperations.apply_rename.
Print Assumptions NormalizedLeanOperations.rounds_rename.
Print Assumptions NormalizedLeanOperations.normal_quiet.
Print Assumptions NormalizedLeanOperations.normal_result_zero.
Print Assumptions NormalizedLeanOperations.canonical_complete.
Print Assumptions NormalizedLeanOperations.canonical_weakened.
