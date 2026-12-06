(** Joint bounds for all retained fields of a simultaneously substituted
    typing memory. Auxiliary-to-memory output simulation is still separate;
    no bound on every constructed auxiliary proof is asserted here. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Typing Preservation Ranks.
From PTSrk.NormalizationComplexity Require Import Bounds Safety Morphisms.
From PTSrk.SelfConsistency Require Import NormalizedTypeJudgments NormalizedTypeStructure
  NormalizedGradeSupport NormalTypeEnvironments RawTypeSubstitution NormalizedNativeProfile
  NormalizedEnvironmentSafety SubstitutedFieldResources NormalizedTypingMemory
  PositiveNormalizationMemory PositiveNormalizationMemoryTyping
  PositiveNormalizationMemoryReduction PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds.

Module TypingMemorySubstitution.
Import NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedGradeSupport.NormalizedGradeSupport
  NormalTypeEnvironments.NormalTypeEnvironments RawTypeSubstitution.RawTypeSubstitution
  NormalizedNativeProfile.NormalizedNativeProfile
  NormalizedEnvironmentSafety.NormalizedEnvironmentSafety
  SubstitutedFieldResources.SubstitutedFieldResources
  NormalizedTypingMemory.NormalizedTypingMemory
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryTyping.PositiveNormalizationMemoryTyping
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence.PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds.

Definition substituted {k n G t T} (P : @typ k G t T) (sigma : Fin k -> memory n) :=
  memory_replace sigma (typing_memory P).

Theorem substituted_erasure k n (G : Ctx nat k) t T (P : typ G t T) (sigma : Fin k -> memory n) :
  erase (substituted P sigma)=replace (fun i=>erase (sigma i)) t.
Proof. unfold substituted; rewrite erase_replace,(proj2 memory_erasure); reflexivity. Qed.

Theorem substituted_raw_safe r k n (G : Ctx nat k) (D : Ctx nat n) t T (P : typ G t T)
  (sigma : Fin k -> memory n) tau ds R :
  wf D -> RawEnvironment r G D (fun i=>erase (sigma i)) tau ds ->
  r<=R -> typ_supported R P -> (forall i,MemorySafe D (sigma i) R) ->
  MemorySafe D (substituted P sigma) R.
Proof.
  intros WD E HR HP HI.
  destruct (context_original _ _ _ _ P) as [WG].
  destruct (proj1 original_typing _ _ WD) as [ND].
  unfold substituted; eapply memory_safe_replace; [exact WG|exact ND| | | | |].
  - rewrite (proj2 memory_erasure); exact (typed_original _ _ _ _ P).
  - exact (raw_environment_native _ _ _ _ _ _ _ _ (context_of_typ P) E).
  - eapply raw_environment_safe; [exact (context_of_typ P)|exact WD|exact E|exact HR|].
    intro i; exact (proj1 (HI i)).
  - intro i; exact (proj2 (HI i)).
  - exact (proj2 memory_supported _ _ _ _ P R HP).
Qed.

Theorem substituted_normal_safe r k n (G : Ctx nat k) (D : Ctx nat n) t T (P : typ G t T)
  (sigma : Fin k -> memory n) R :
  wf D -> Environment r G D (fun i=>erase (sigma i)) ->
  r<=R -> typ_supported R P -> (forall i,GarbageSafe D (sigma i) R) ->
  MemorySafe D (substituted P sigma) R.
Proof.
  intros WD E HR HP HI.
  destruct (context_original _ _ _ _ P) as [WG].
  destruct (proj1 original_typing _ _ WD) as [ND].
  unfold substituted; eapply memory_safe_replace; [exact WG|exact ND| | | |exact HI|].
  - rewrite (proj2 memory_erasure); exact (typed_original _ _ _ _ P).
  - exact (normal_environment_typed _ _ _ _ _ _ (context_of_typ P) E).
  - intro i; destruct (normal_environment_safe _ _ _ _ _ _ (context_of_typ P) WD E i) as [HS HL].
    split; [eapply safe_monotone; eassumption|].
    intros EL q HQ; pose proof (HL EL q HQ); lia.
  - exact (proj2 memory_supported _ _ _ _ P R HP).
Qed.

Lemma safe_memory_descendant n (D : Ctx nat n) m T R M v :
  @Preservation.wf nat RankSorts n D -> @Typing.typ nat RankSorts n D (erase m) T ->
  MemorySafe D m R -> memory_nodes m<=M*M -> memory_reduces n m v ->
  memory_nodes v<=field_cap R M.
Proof.
  intros WD PT HS HM HV.
  pose proof (rank_safe_memory_normal _ _ _ _ _ WD PT HS) as HN.
  eapply Nat.le_trans.
  - exact (normal_form_bounds_reduct n m (memory_rounds (S R) m) v
      (memory_rounds_reduces _ _ _) HN HV).
  - eapply Nat.le_trans; [apply memory_rounds_nodes|].
    unfold field_cap; apply tower_monotone; lia.
Qed.

Theorem raw_descendants r k n (G : Ctx nat k) (D : Ctx nat n) t T (P : typ G t T)
  (sigma : Fin k -> memory n) tau ds R M v :
  wf D -> RawEnvironment r G D (fun i=>erase (sigma i)) tau ds ->
  r<=R -> typ_supported R P -> (forall i,MemorySafe D (sigma i) R) ->
  memory_nodes (typing_memory P)<=M -> 1<=M -> (forall i,memory_nodes (sigma i)<=M) ->
  memory_reduces n (substituted P sigma) v -> memory_nodes v<=field_cap R M.
Proof.
  intros WD E HR HP HI HM HMpos HMimages HV.
  destruct (proj1 original_typing _ _ WD) as [ND].
  eapply safe_memory_descendant; [exact ND| | | |exact HV].
  - rewrite substituted_erasure; eapply typing_replace; [exact (typed_original _ _ _ _ P)|].
    exact (raw_environment_native _ _ _ _ _ _ _ _ (context_of_typ P) E).
  - exact (substituted_raw_safe _ _ _ _ _ _ _ P _ _ _ R WD E HR HP HI).
  - unfold substituted; eapply Nat.le_trans; [apply memory_replace_nodes; eassumption|].
    apply Nat.mul_le_mono_r; exact HM.
Qed.

Theorem normal_descendants r k n (G : Ctx nat k) (D : Ctx nat n) t T (P : typ G t T)
  (sigma : Fin k -> memory n) R M v :
  wf D -> Environment r G D (fun i=>erase (sigma i)) ->
  r<=R -> typ_supported R P -> (forall i,GarbageSafe D (sigma i) R) ->
  memory_nodes (typing_memory P)<=M -> 1<=M -> (forall i,memory_nodes (sigma i)<=M) ->
  memory_reduces n (substituted P sigma) v -> memory_nodes v<=field_cap R M.
Proof.
  intros WD E HR HP HI HM HMpos HMimages HV.
  destruct (proj1 original_typing _ _ WD) as [ND].
  eapply safe_memory_descendant; [exact ND| | | |exact HV].
  - rewrite substituted_erasure; eapply typing_replace; [exact (typed_original _ _ _ _ P)|].
    exact (normal_environment_typed _ _ _ _ _ _ (context_of_typ P) E).
  - exact (substituted_normal_safe _ _ _ _ _ _ _ P _ R WD E HR HP HI).
  - unfold substituted; eapply Nat.le_trans; [apply memory_replace_nodes; eassumption|].
    apply Nat.mul_le_mono_r; exact HM.
Qed.

End TypingMemorySubstitution.
Print Assumptions TypingMemorySubstitution.substituted_erasure.
Print Assumptions TypingMemorySubstitution.substituted_raw_safe.
Print Assumptions TypingMemorySubstitution.substituted_normal_safe.
Print Assumptions TypingMemorySubstitution.safe_memory_descendant.
Print Assumptions TypingMemorySubstitution.raw_descendants.
Print Assumptions TypingMemorySubstitution.normal_descendants.
