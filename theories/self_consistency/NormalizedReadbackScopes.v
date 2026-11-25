(** Scope bounds for actual normal outputs. The original raw input memory
    bounds scopes reached only in generated classifier/context evidence. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction PositiveNormalizationMemoryBounds
  MemoryFieldCoverage MemoryScopeCoverage NormalizedScopeFields
  PositiveNormalizationReadback NormalizationReadbackScripts NormalFormAlgebra
  NormalTypeEnvironments RawTypeSubstitution NormalizedTypeJudgments NormalizedTypeStructure
  NormalizedRedexAllowance NormalizedMemorySafety NormalizedMemoryDescent
  NormalizedLeanMemory NormalizedLeanSafety NormalizedLeanOperations
  NormalizedLeanEnvironments NormalizedLeanCoverage NormalizedLeanReadback
  NormalizedLeanTransport NormalizedLeanBudgets.
Module NormalizedReadbackScopes.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  MemoryFieldCoverage.MemoryFieldCoverage MemoryScopeCoverage.MemoryScopeCoverage
  NormalizedScopeFields.NormalizedScopeFields
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts NormalFormAlgebra.NormalFormAlgebra
  NormalTypeEnvironments.NormalTypeEnvironments RawTypeSubstitution.RawTypeSubstitution
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeStructure.NormalizedTypeStructure NormalizedRedexAllowance.NormalizedRedexAllowance
  NormalizedMemorySafety.NormalizedMemorySafety NormalizedMemoryDescent.NormalizedMemoryDescent
  NormalizedLeanMemory.NormalizedLeanMemory NormalizedLeanSafety.NormalizedLeanSafety
  NormalizedLeanOperations.NormalizedLeanOperations NormalizedLeanEnvironments.NormalizedLeanEnvironments
  NormalizedLeanCoverage.NormalizedLeanCoverage NormalizedLeanReadback.NormalizedLeanReadback
  NormalizedLeanTransport.NormalizedLeanTransport NormalizedLeanBudgets.NormalizedLeanBudgets.

Theorem covered_output n (G:Ctx nat n) t T (P:typ G t T) (W:wf G) m B :
  normalb t=true -> context_scopes W<=B -> covers (canonical P) m -> scopes m<=B ->
  typing_scopes P<=B.
Proof.
  intros HN HW HC HM;apply (complete_scopes _ _ _ _ P HN W B HW).
  rewrite <-(quiet_pass_scopes _ (lean P) (lean_quiet _ _ _ _ P HN)).
  eapply Nat.le_trans;[exact (covered_scopes _ _ _ HC)|exact HM].
Qed.

Theorem readback_scopes n (G:Ctx nat n) t T (P:typ G t T) h d v V
  (Q:typ G v V) (W:wf G) B :
  memory_normal (memory_rounds h (lean P))=true -> readN t d=Some v ->
  context_scopes W<=B -> scopes (memory_rounds h (lean P))<=B -> typing_scopes Q<=B.
Proof.
  intros HN ER HW HM;apply (covered_output _ _ _ _ Q W _ B
    (proj1 (proj1 readback_formed _ _ _ _ ER)) HW
    (readback_coverage _ _ _ _ P _ _ _ _ Q HN ER) HM).
Qed.

Corollary bounded_readback n (G:Ctx nat n) t T (P:typ G t T) R M d v V
  (Q:typ G v V) (W:wf G) B :
  allowance P<=R -> memory_nodes (lean P)<=M -> context_scopes W<=B -> readN t d=Some v ->
  typing_scopes Q<=Nat.max B (n+tower (S R) (2*M+2)).
Proof.
  intros HP HM HW ER;apply (readback_scopes _ _ _ _ P (S R) d _ _ Q W).
  - apply (lean_normal _ _ _ _ P _ HP).
  - exact ER.
  - lia.
  - pose proof (scope_nodes _ (memory_rounds (S R) (lean P))) as HS.
    pose proof (memory_rounds_nodes _ (S R) (lean P)) as HN.
    assert (HT:tower (S R) (2*memory_nodes (lean P)+2)<=tower (S R) (2*M+2))
      by (apply tower_monotone;lia).
    lia.
Qed.

Theorem hereditary_scopes r k n (G:Ctx nat k) (D:Ctx nat n) t T (P:typ G t T)
  sigma mu (WD:wf D) B M K v V (Q:typ D v V) :
  normalb t=true -> Environment r G D sigma -> (forall i,erase (mu i)=sigma i) ->
  (forall i,Safe (mu i) D 0) -> CoveredImages r G D sigma mu ->
  context_scopes WD<=B -> memory_nodes (lean P)<=M -> 1<=K ->
  (forall i,memory_nodes (mu i)<=K) -> replace_nf r t sigma=Some v ->
  typing_scopes Q<=Nat.max B (n+tower (S r) (2*(M*K)+2)).
Proof.
  intros HN E HE HS HC HB HM HK HI EV.
  pose proof (replacement_normal _ _ _ _ _ _ HN (environment_normal _ _ _ _ E) EV) as HV.
  apply (covered_output _ _ _ _ Q WD (memory_rounds (S r) (memory_replace mu (lean P))) _ HV);
    [lia|exact (coverage r _ _ _ _ P HN _ _ _ _ WD E HE HS HC _ _ Q EV)|].
  pose proof (scope_nodes _ (memory_rounds (S r) (memory_replace mu (lean P)))) as HT.
  pose proof (replaced_bound _ _ _ _ _ _ _ P mu M K
    (memory_rounds (S r) (memory_replace mu (lean P))) HN WD
    (environment_ext _ _ _ _ _ _ _ HE E) HS HM HK HI (memory_rounds_reduces _ (S r) _)) as HM'.
  lia.
Qed.

Theorem composed_scopes r R k n (G:Ctx nat k) (D:Ctx nat n) t T N TN
  (P:typ G t T) (PN:typ G N TN) sigma tau ds mu nu dt v V (Q:typ D v V) (WD:wf D) B :
  MemoryEnvironment r R G D sigma tau ds mu nu -> readN t dt=Some N ->
  context_scopes WD<=B ->
  scopes (memory_rounds (S (Nat.max (Nat.max R (allowance P)) r)) (memory_replace mu (lean P)))<=B ->
  replace_nf r N tau=Some v -> typing_scopes Q<=B.
Proof.
  intros E ER HW HM EV.
  pose proof (raw_input_normal _ _ _ _ _ _ _ _ P _ _ _ _ _ WD E) as HN.
  destruct E as [E HE HEN HS HSN HI HC].
  pose proof (proj1 (proj1 readback_formed _ _ _ _ ER)) as HT.
  apply (covered_output _ _ _ _ Q WD
    (memory_rounds (S (Nat.max (Nat.max R (allowance P)) r)) (memory_replace mu (lean P))) B
    (replacement_normal _ _ _ _ _ _ HT (environment_normal _ _ _ _
      (normalized_environment _ _ _ _ _ _ E)) EV) HW).
  - exact (composed_coverage _ _ _ _ _ _ _ _ _ P PN _ _ _ _ _ _ _ Q
      WD ER (normalized_environment _ _ _ _ _ _ E) HEN HSN HC HI HN EV).
  - exact HM.
Qed.
End NormalizedReadbackScopes.
Print Assumptions NormalizedReadbackScopes.covered_output.
Print Assumptions NormalizedReadbackScopes.readback_scopes.
Print Assumptions NormalizedReadbackScopes.bounded_readback.
Print Assumptions NormalizedReadbackScopes.hereditary_scopes.
Print Assumptions NormalizedReadbackScopes.composed_scopes.
