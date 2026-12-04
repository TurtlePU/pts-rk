(** Normalize an input, then hereditarily substitute its normal result,
    while retaining the ORIGINAL raw-substituted memory as the bound. This
    composes existing coverage instead of bounding an expanded intermediate
    derivation. Raw image reductions are explicit. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds MemoryFieldCoverage MemoryNormalResults
  PositiveNormalizationReadback NormalizationReadbackScripts NormalFormAlgebra
  NormalizedTypeJudgments NormalizedTypeStructure NormalTypeEnvironments
  NormalizedRedexAllowance NormalizedMemorySafety NormalizedTypingMemory
  NormalizedLeanMemory NormalizedLeanOperations NormalizedLeanSafety
  NormalizedLeanEnvironments NormalizedLeanCoverage NormalizedLeanReadback.
Module NormalizedLeanTransport.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence.PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  MemoryFieldCoverage.MemoryFieldCoverage MemoryNormalResults.MemoryNormalResults
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts NormalFormAlgebra.NormalFormAlgebra
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalTypeEnvironments.NormalTypeEnvironments NormalizedRedexAllowance.NormalizedRedexAllowance
  NormalizedMemorySafety.NormalizedMemorySafety NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedLeanMemory.NormalizedLeanMemory NormalizedLeanOperations.NormalizedLeanOperations
  NormalizedLeanSafety.NormalizedLeanSafety NormalizedLeanEnvironments.NormalizedLeanEnvironments
  NormalizedLeanCoverage.NormalizedLeanCoverage NormalizedLeanReadback.NormalizedLeanReadback.

Lemma reduction_renamed k (t u:memory k) : memory_reduces k t u ->
  forall n rho,memory_reduces n (memory_rename rho t) (memory_rename rho u).
Proof.
  intro H;induction H;intros;[constructor|].
  eapply rtc_trans;[|apply IHRTC].
  apply parallel_reduces,parallel_rename;destruct H as [j H];exact (step_parallel _ _ _ _ H).
Qed.
Lemma lifted_reductions k n (mu nu:Fin k->memory n) :
  (forall i,memory_reduces n (mu i) (nu i)) ->
  forall i,memory_reduces (S n) (memory_transpose mu i) (memory_transpose nu i).
Proof.
  intros H i;dependent elimination i;cbn [memory_transpose fin_match];[constructor|apply reduction_renamed,H].
Qed.
Theorem images_reduced k (t:memory k) : forall n (mu nu:Fin k->memory n),
  (forall i,memory_reduces n (mu i) (nu i)) ->
  memory_reduces n (memory_replace mu t) (memory_replace nu t).
Proof.
  induction t;intros dest mu nu H;cbn [memory_replace].
  - constructor.
  - apply reduces_pi;[apply IHt1,H|apply IHt2,lifted_reductions,H].
  - apply H.
  - apply reduces_lam;[apply IHt1,H|apply IHt2,lifted_reductions,H].
  - apply reduces_app;[apply IHt1,H|apply IHt2,H].
  - apply reduces_keep;[apply IHt1,H|apply IHt2,H].
Qed.

Theorem composed_coverage r k n (G:Ctx nat k) (D:Ctx nat n) t T N TN
  (P:typ G t T) (PN:typ G N TN) dt tau mu nu h v V (Q:typ D v V) :
  wf D -> readN t dt=Some N -> Environment r G D tau ->
  (forall i,erase (nu i)=tau i) -> (forall i,Safe (nu i) D 0) ->
  CoveredImages r G D tau nu -> (forall i,memory_reduces n (mu i) (nu i)) ->
  memory_normal (memory_rounds h (memory_replace mu (lean P)))=true ->
  replace_nf r N tau=Some v ->
  covers (canonical Q) (memory_rounds h (memory_replace mu (lean P))).
Proof.
  intros WD ER E HE HS HC HI HNormal EV.
  pose proof (proj1 (proj1 readback_formed _ _ _ _ ER)) as HN.
  pose (NP:=memory_rounds (S (allowance P)) (lean P)).
  pose proof (lean_normal _ _ _ _ P _ (Nat.le_refl _)) as HNP.
  pose proof (readback_coverage _ _ _ _ P _ _ _ _ PN HNP ER) as HCP.
  pose (NN:=memory_rounds (S r) (memory_replace nu (lean PN))).
  assert (HNN:memory_normal NN=true).
  { exact (replaced_normal _ _ _ _ _ _ _ PN nu HN WD (environment_ext _ _ _ _ _ _ _ HE E) HS). }
  pose proof (coverage r _ _ _ _ PN HN _ _ _ _ WD E HE HS HC _ _ Q EV) as HCQ.
  assert (HRL:memory_reduces n (memory_replace nu (canonical PN)) NN).
  { apply (reaches_normal _ (memory_replace nu (lean PN)) NN);
      [apply memory_rounds_reduces|exact HNN|apply reduction_replaced,pass_reduces]. }
  assert (HRR:memory_reduces n (memory_replace nu NP) (memory_rounds h (memory_replace mu (lean P)))).
  { apply (reaches_normal _ (memory_replace mu (lean P)));
      [apply memory_rounds_reduces|exact HNormal|].
    eapply rtc_trans;[apply images_reduced,HI|apply reduction_replaced,memory_rounds_reduces]. }
  eapply cover_trans;[exact HCQ|].
  eapply normal_results;[|exact HRL|exact HNN|exact HRR|exact HNormal].
  apply MemoryFieldCoverage.MemoryFieldCoverage.replaced;[exact HCP|intro i;apply reflexive].
Qed.

Corollary composed_fields r k n (G:Ctx nat k) (D:Ctx nat n) t T N TN
  (P:typ G t T) (PN:typ G N TN) dt tau mu nu h v V (Q:typ D v V) (WD:wf D) B :
  readN t dt=Some N -> Environment r G D tau ->
  (forall i,erase (nu i)=tau i) -> (forall i,Safe (nu i) D 0) ->
  CoveredImages r G D tau nu -> (forall i,memory_reduces n (mu i) (nu i)) ->
  memory_normal (memory_rounds h (memory_replace mu (lean P)))=true ->
  context_fields WD<=B -> memory_nodes (memory_rounds h (memory_replace mu (lean P)))<=B ->
  replace_nf r N tau=Some v -> typing_fields Q<=B.
Proof.
  intros ER E HE HS HC HI HM HW HSize EV.
  pose proof (proj1 (proj1 readback_formed _ _ _ _ ER)) as HN.
  apply (canonical_complete _ _ _ _ Q WD B
    (replacement_normal _ _ _ _ _ _ HN (environment_normal _ _ _ _ E) EV) HW).
  eapply Nat.le_trans;[apply (field_bound _ _ _ (composed_coverage _ _ _ _ _ _ _ _ _ P PN _ _ _ _ _ _ _ Q
    WD ER E HE HS HC HI HM EV))|].
  eapply Nat.le_trans;[apply fields_nodes|exact HSize].
Qed.

End NormalizedLeanTransport.
Print Assumptions NormalizedLeanTransport.images_reduced.
Print Assumptions NormalizedLeanTransport.composed_coverage.
Print Assumptions NormalizedLeanTransport.composed_fields.
