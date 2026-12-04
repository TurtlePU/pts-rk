(** Application codomains are bounded from the raw argument and original
    normal codomain memories. Expanded intermediate proof size is not iterated. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds Runtime.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction PositiveNormalizationMemoryBounds
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizationScriptWorkers
  NormalFormAlgebra NormalTypeEnvironments NormalizedTypeJudgments NormalizedTypeStructure
  NormalizedHereditarySubstitution NormalizedTypingMemory NormalizedGradeSupport
  NormalizedRedexAllowance NormalizedLeanMemory NormalizedLeanEnvironments NormalizedLeanBudgets
  NormalizedRawSingleFields NormalizedScopeFields MemoryScopeCoverage NormalizedReadbackScopes
  NormalizedAssemblyBounds.
Module NormalizedCodomainAssembly.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts NormalizationScriptWorkers.NormalizationScriptWorkers
  NormalFormAlgebra.NormalFormAlgebra NormalTypeEnvironments.NormalTypeEnvironments
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedHereditarySubstitution.NormalizedHereditarySubstitution
  NormalizedTypingMemory.NormalizedTypingMemory NormalizedGradeSupport.NormalizedGradeSupport
  NormalizedRedexAllowance.NormalizedRedexAllowance NormalizedLeanMemory.NormalizedLeanMemory
  NormalizedLeanEnvironments.NormalizedLeanEnvironments NormalizedLeanBudgets.NormalizedLeanBudgets
  NormalizedRawSingleFields.NormalizedRawSingleFields NormalizedScopeFields.NormalizedScopeFields
  MemoryScopeCoverage.MemoryScopeCoverage NormalizedReadbackScopes.NormalizedReadbackScopes
  NormalizedAssemblyBounds.NormalizedAssemblyBounds.

Theorem codomain_memory n (G:Ctx nat n) A B u U C du dc a b
  (PA:typ G A (𝓤 a)) (PB:typ (G&A) B (𝓤 b))
  (Pu:typ G u A) (PUN:typ G U A) (PC:typ G C (𝓤 b)) R h :
  normalb B=true -> readN u du=Some U -> readN (subst B U) dc=Some C -> a<=R ->
  typ_supported R PB -> typ_supported R Pu -> typ_supported R PC ->
  n<=cap R h -> memory_nodes (typing_memory PB)<=cap R h ->
  memory_nodes (typing_memory Pu)<=cap R h ->
  memory_nodes (typing_memory PC)<=cap R (h+2*R+297).
Proof.
  intros HNB ER EC Har HPB HPu HPC Hn HMB HMu.
  pose proof (type_normal _ _ _ _ Pu) as HA.
  pose proof (proj1 (proj1 readback_formed _ _ _ _ ER)) as HU.
  pose (W:=context_of_typ Pu).
  pose (E:=single_environment_memory R n G A u U du a PA Pu PUN HA ER Har).
  pose (EN:=single_environment R n G A U a PA HA PUN HU Har).
  destruct (sorted_replacement R _ _ _ _ PB HNB n G _ W EN) as [V [EV [HV PV]]].
  pose proof (replacement_readback _ _ _ _ _ _ HNB (environment_normal _ _ _ _ EN) EV) as RV.
  change (readN (subst B U) (replacement_script R B (@push nat 0 n U))=Some V) in RV.
  assert (V=C) by (eapply (proj1 script_unique);[exact RV|exact EC]);subst V.
  pose proof (supported_allowance _ _ _ _ PB R HPB) as AB.
  pose proof (supported_allowance _ _ _ _ Pu R HPu) as Au.
  assert (EMax:Nat.max (Nat.max (allowance Pu) (allowance PB)) R=R) by lia.
  pose proof (lean_memory_bound _ _ _ _ PB) as LB.
  pose proof (lean_memory_bound _ _ _ _ Pu) as Lu.
  pose (raw:=memory_replace (single_memory (lean Pu)) (lean PB)).
  pose (N:=memory_rounds (S R) raw).
  assert (HN:memory_normal N=true).
  { pose proof (raw_input_normal R (allowance Pu) (S n) n (G&A) G B (𝓤 b) PB
      (@push nat 0 n u) (@push nat 0 n U) (single_scripts 0 n du)
      (single_memory (lean Pu)) (single_memory (argument_memory Pu)) W E) as H.
    rewrite EMax in H;exact H. }
  assert (HB:memory_nodes raw<=cap R h*cap R h).
  { eapply Nat.le_trans;[apply memory_replace_nodes with (B:=cap R h)|].
    - pose proof (cap_seed R h);lia.
    - intro i;dependent elimination i;cbn [single_memory fin_match memory_nodes];
        [lia|pose proof (cap_seed R h);lia].
    - nia. }
  assert (HNSize:memory_nodes N<=cap R (h+R+17)).
  { eapply Nat.le_trans;[apply memory_rounds_nodes|].
    eapply Nat.le_trans with (m:=tower (S R) (2*(cap R h*cap R h)+2));
      [apply tower_monotone;lia|apply cap_profile]. }
  pose proof (context_memory_bound _ _ _ _ Pu W) as HW.
  pose proof (proj1 fields_retained _ _ W) as HWF.
  pose proof (context_scope_memory _ _ W) as HWK.
  pose proof (cap_mono R h (h+R+17) ltac:(lia)) as HC.
  pose proof (cap_linear R (h+R+17)) as HS.
  pose proof (scope_nodes _ N) as HNScope.
  assert (HF:typing_fields PC<=cap R (h+R+17+16)).
  { apply (normal_fields R (allowance Pu) (S n) n (G&A) G B (𝓤 b) B (𝓤 b) PB PB
      (@push nat 0 n u) (@push nat 0 n U) (single_scripts 0 n du)
      (single_memory (lean Pu)) (single_memory (argument_memory Pu)) (quote B) C (𝓤 b) PC W _
      E (proj2 (quote_normal _ _ HNB))).
    - apply (bounded_normal _ raw N);[apply memory_rounds_reduces|exact HN|lia].
    - lia.
    - exact EV. }
  assert (HK:typing_scopes PC<=cap R (h+R+17+16)).
  { apply (composed_scopes R (allowance Pu) (S n) n (G&A) G B (𝓤 b) B (𝓤 b) PB PB
      (@push nat 0 n u) (@push nat 0 n U) (single_scripts 0 n du)
      (single_memory (lean Pu)) (single_memory (argument_memory Pu)) (quote B) C (𝓤 b) PC W _
      E (proj2 (quote_normal _ _ HNB))).
    - lia.
    - rewrite EMax;change (scopes N<=cap R (h+R+17+16));lia.
    - exact EV. }
  replace (h+2*R+297) with ((h+R+17+16)+R+264) by lia.
  exact (reassemble _ _ _ _ PC R _ HPC HK HF).
Qed.
End NormalizedCodomainAssembly.
Print Assumptions NormalizedCodomainAssembly.codomain_memory.
