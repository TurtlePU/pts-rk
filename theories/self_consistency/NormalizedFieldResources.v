(** Independent profiles of actual raw substitutions and all retained typing
    fields. Bounds retain the existing field_cap and script interfaces. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback StandardReadback NormalFormAlgebra NormalTypeEnvironments
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedGradeSupport RawTypeSubstitution
  NormalizedRedexAllowance NormalizedMemorySafety NormalizedMemorySubstitution
  NormalizedMemoryDescent NormalizedMemoryFields NormalizedEnvironmentAllowance
  PositiveNormalizationMemory PositiveNormalizationMemoryReduction PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds PositiveNormalizationReductionProfile
  NormalizedTypingMemory TypingMemorySubstitution SubstitutedFieldResources.

Module NormalizedFieldResources.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback StandardReadback.StandardReadback NormalFormAlgebra.NormalFormAlgebra
  NormalTypeEnvironments.NormalTypeEnvironments NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeStructure.NormalizedTypeStructure NormalizedGradeSupport.NormalizedGradeSupport
  RawTypeSubstitution.RawTypeSubstitution NormalizedRedexAllowance.NormalizedRedexAllowance
  NormalizedMemorySafety.NormalizedMemorySafety NormalizedMemorySubstitution.NormalizedMemorySubstitution
  NormalizedMemoryDescent.NormalizedMemoryDescent NormalizedMemoryFields.NormalizedMemoryFields
  NormalizedEnvironmentAllowance.NormalizedEnvironmentAllowance
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence.PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  NormalizedTypingMemory.NormalizedTypingMemory TypingMemorySubstitution.TypingMemorySubstitution
  SubstitutedFieldResources.SubstitutedFieldResources.

Theorem memory_descendant n (D : Ctx nat n) m R M v :
  Safe m D R -> memory_nodes m<=M*M -> memory_reduces n m v ->
  memory_nodes v<=field_cap R M.
Proof.
  intros HS HM HV.
  pose proof (NormalizedMemoryDescent.rounds_normal _ _ _ D HS) as HN.
  eapply Nat.le_trans.
  - exact (normal_form_bounds_reduct _ _ _ _ (memory_rounds_reduces _ _ _) HN HV).
  - eapply Nat.le_trans;[apply memory_rounds_nodes|].
    unfold field_cap;apply tower_monotone;lia.
Qed.

Theorem raw_memories r k n (G : Ctx nat k) (D : Ctx nat n) t T (P : typ G t T)
  (sigma : Fin k -> memory n) tau ds R :
  wf D -> RawEnvironment r G D (fun i=>erase (sigma i)) tau ds ->
  r<=R -> typ_supported R P -> (forall i,Safe (sigma i) D R) ->
  Safe (substituted P sigma) D R.
Proof.
  intros WD EE Hr HP HI.
  assert (ES : NormalizedAllowanceSubstitution.NormalizedAllowanceSubstitution.ImagesSafe
    r R D (fun i=>erase (sigma i))).
  { eapply raw_images;[exact (context_of_typ P)|exact WD|exact EE|].
    intro i;exact (safe_bound _ _ _ _ (HI i)). }
  pose proof (safe_replacement _ (typing_memory P) G R r n D sigma tau ds WD EE ES HI
    (proj2 fields_safe _ _ _ _ P _ HP)) as HS.
  replace (Nat.max R r) with R in HS by lia;exact HS.
Qed.

Theorem normal_memories r k n (G : Ctx nat k) (D : Ctx nat n) t T (P : typ G t T)
  (sigma : Fin k -> memory n) R :
  wf D -> Environment r G D (fun i=>erase (sigma i)) ->
  r<=R -> typ_supported R P -> (forall i,Safe (sigma i) D R) ->
  Safe (substituted P sigma) D R.
Proof.
  intros WD E Hr HP HI;eapply raw_memories;
    [exact WD|exact (normal_raw_environment _ _ _ _ _ _ E)|exact Hr|exact HP|exact HI].
Qed.

Theorem raw_descendants r k n (G : Ctx nat k) (D : Ctx nat n) t T (P : typ G t T)
  (sigma : Fin k -> memory n) tau ds R M v :
  wf D -> RawEnvironment r G D (fun i=>erase (sigma i)) tau ds ->
  r<=R -> typ_supported R P -> (forall i,Safe (sigma i) D R) ->
  memory_nodes (typing_memory P)<=M -> 1<=M -> (forall i,memory_nodes (sigma i)<=M) ->
  memory_reduces n (substituted P sigma) v -> memory_nodes v<=field_cap R M.
Proof.
  intros WD EE Hr HP HI HM Hpos Himages HV.
  eapply memory_descendant;[exact (raw_memories _ _ _ _ _ _ _ P _ _ _ _ WD EE Hr HP HI)| |exact HV].
  unfold substituted;eapply Nat.le_trans;[apply memory_replace_nodes;[exact Hpos|exact Himages]|].
  apply Nat.mul_le_mono_r;exact HM.
Qed.

Theorem raw_profile r k n (G : Ctx nat k) (D : Ctx nat n) sigma tau ds t T (P : typ G t T) R M :
  wf D -> RawEnvironment r G D sigma tau ds -> r<=R -> typ_supported R P ->
  (forall i,TermBound D (sigma i) R) ->
  nodes t<=M -> 1<=M -> (forall i,nodes (sigma i)<=M) ->
  Profile (replace sigma t) (field_cap R M) (field_cap R M).
Proof.
  intros WD EE Hr HP HI HT HM HS.
  destruct (raw_bound r R k n G D sigma tau ds t T P WD EE Hr
    (supported_allowance _ _ _ _ P _ HP) HI) as [V [Q HQ]].
  apply profile_field_bound;[exact HT|exact HM|exact HS|].
  exact (independent_profile _ _ _ _ Q _ HQ).
Qed.

Theorem raw_readback r k n (G : Ctx nat k) (D : Ctx nat n)
  sigma tau ds t T (P : typ G t T) R M d N V :
  wf D -> RawEnvironment r G D sigma tau ds -> r<=R -> typ_supported R P ->
  (forall i,TermBound D (sigma i) R) ->
  nodes t<=M -> 1<=M -> (forall i,nodes (sigma i)<=M) ->
  readN t d=Some N -> replace_nf r N tau=Some V ->
  nodes V<=field_cap R M /\ expansions (transported_script r d t sigma ds)<=field_cap R M.
Proof.
  intros WD EE Hr HP HI HT HM HS ER EV.
  pose proof (raw_profile _ _ _ _ _ _ _ _ _ _ P R M WD EE Hr HP HI HT HM HS) as Hprof.
  pose proof (transported_readback _ _ _ _ _ _ _ _ _ _ ER
    (raw_environment_reads _ _ _ _ _ _ EE) EV) as Eout.
  destruct (readback_profile_bound _ _ _ _ _ _ Hprof Eout);auto.
Qed.

End NormalizedFieldResources.
Print Assumptions NormalizedFieldResources.memory_descendant.
Print Assumptions NormalizedFieldResources.raw_memories.
Print Assumptions NormalizedFieldResources.normal_memories.
Print Assumptions NormalizedFieldResources.raw_descendants.
Print Assumptions NormalizedFieldResources.raw_profile.
Print Assumptions NormalizedFieldResources.raw_readback.
