(** Bounds for the substituted memory of an already observed auxiliary typing.
    Each entry carries its own typing payload. The ordinary PTS substitution
    theorem supplies the new root before hereditary replacement is run. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Typing Preservation Ranks AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds Morphisms Safety.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryTyping PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds NormalizedTypeJudgments NormalizedNativeProfile
  NormalizedEnvironmentSafety NormalTypeEnvironments NormalizedTypingMemory
  NormalizedMemoryMetadata NormalizedLeanSafety NormalizedTypeStructure
  NormalizedLeanBudgets OriginalMemoryWorkerProfile BinaryPartialWorkerBounds NormalFormPartialCalls
  NormalFormProfileFuel.

Module TypedWorkerOriginMemory.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryTyping.PositiveNormalizationMemoryTyping
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedNativeProfile.NormalizedNativeProfile
  NormalizedEnvironmentSafety.NormalizedEnvironmentSafety NormalTypeEnvironments.NormalTypeEnvironments
  NormalizedTypingMemory.NormalizedTypingMemory NormalizedMemoryMetadata.NormalizedMemoryMetadata
  NormalizedLeanBudgets.NormalizedLeanBudgets OriginalMemoryWorkerProfile.OriginalMemoryWorkerProfile.

Lemma metadata_safe n (m : memory n) : metadata_normal m ->
  forall G a b, GarbageSafe G m a -> GarbageSafe G m b.
Proof.
  induction m; intros HM G a b HG; cbn [metadata_normal GarbageSafe] in *; try exact I.
  - destruct HM,HG; split; [eapply IHm1|eapply IHm2]; eassumption.
  - destruct HM,HG; split; [eapply IHm1|eapply IHm2]; eassumption.
  - destruct HM,HG; split; [eapply IHm1|eapply IHm2]; eassumption.
  - destruct HM as [HT HQ], HG as [GT [GG [U [TU _]]]].
    destruct (proj1 (quiet_parts _ _) HQ) as [HN HM]. split; [eapply IHm1; eassumption|].
    split; [eapply IHm2; eassumption|]. exists U; split; [exact TU|apply normal_rank_safe,HN].
Qed.

Lemma retained_garbage n G t T (P : @typ n G t T) r : GarbageSafe G (typing_memory P) r.
Proof.
  pose proof (proj2 NormalizedLeanSafety.NormalizedLeanSafety.budget_supported _ _ _ _ P _ (Nat.le_refl _)) as HS.
  eapply metadata_safe; [exact (proj2 retained_normal _ _ _ _ P)|exact (proj2 (proj2 memory_supported _ _ _ _ P _ HS))].
Qed.

Section Replacement.
Context {k n} {G : Ctx nat k} {D : Ctx nat n} {t T : Term nat k}.
Variable P : typ G t T.
Variable sigma : Fin k -> Term nat n.
Variable types : Fin k -> Term nat n.
Variable images : forall i, typ D (sigma i) (types i).
Let mu := fun i => typing_memory (images i).
Variable r : nat.
Variable WD : wf D.
Variable E : Environment r G D sigma.
Variable normal : normalb t = true.

Theorem substituted_safe : MemorySafe D (memory_replace mu (typing_memory P)) r.
Proof.
  assert (EQ : forall i, erase (mu i)=sigma i) by (intro i;apply (proj2 memory_erasure)).
  pose (WG := NormalizedTypeStructure.NormalizedTypeStructure.context_of_typ P).
  destruct (context_original _ _ _ _ P) as [NG].
  destruct (proj1 original_typing _ _ WD) as [ND].
  eapply memory_safe_replace; [exact NG|exact ND| | | | |].
  - rewrite (proj2 memory_erasure). exact (typed_original _ _ _ _ P).
  - intros i; rewrite EQ. rewrite (replace_ext _ sigma); [exact (normal_environment_typed _ _ _ _ _ _ WG E i)|exact EQ].
  - intros i; rewrite EQ. exact (normal_environment_safe _ _ _ _ _ _ WG WD E i).
  - intro i;apply retained_garbage.
  - split; [rewrite (proj2 memory_erasure); apply normal_rank_safe,normal|apply retained_garbage].
Qed.

Theorem substituted_fields M K : memory_nodes (typing_memory P)<=M -> 1<=K ->
  (forall i, memory_nodes (mu i)<=K) ->
  profiled (memory_replace mu (typing_memory P)) (tower (S r) (2*(M*K)+2)).
Proof.
  intros HP HK HI.
  pose (root := memory_replace mu (typing_memory P)).
  destruct (proj1 original_typing _ _ WD) as [ND].
  assert (typed : @Typing.typ nat RankSorts n D (erase root) (replace sigma T)).
  { unfold root; rewrite erase_replace,(proj2 memory_erasure).
    rewrite (replace_ext _ sigma); [eapply typing_replace; [exact (typed_original _ _ _ _ P)|exact (normal_environment_typed _ _ _ _ _ _ (NormalizedTypeStructure.NormalizedTypeStructure.context_of_typ P) E)]|
      intro i;apply (proj2 memory_erasure)]. }
  apply bounded_fields. apply (bounded_normal n root (memory_rounds (S r) root));
    [apply memory_rounds_reduces|eapply rank_safe_memory_normal;[exact ND|exact typed|exact substituted_safe]|].
  eapply Nat.le_trans; [apply memory_rounds_nodes|]. apply tower_monotone.
  pose proof (memory_replace_nodes _ (typing_memory P) _ mu K HK HI);unfold root;nia.
Qed.
Corollary hidden_partial M K addr q d : memory_nodes (typing_memory P)<=M -> 1<=K ->
  (forall i, memory_nodes (mu i)<=K) ->
  BinaryPartialWorkerBounds.field (memory_replace mu (typing_memory P)) addr = Some (BinaryPartialWorkerBounds.input q) ->
  RTC NormalFormPartialCalls.calls q d ->
  NormalFormProfileFuel.subject_nodes d <= tower (S r) (2*(M*K)+2).
Proof.
  intros size positive image_size entry path.
  pose proof (BinaryPartialWorkerBounds.field_profile _ _ _ (substituted_fields M K size positive image_size) addr) as field.
  rewrite entry in field. eapply NormalFormProfileFuel.partial_subject; [exact path|].
  destruct q; exact field.
Qed.
End Replacement.
End TypedWorkerOriginMemory.

Print Assumptions TypedWorkerOriginMemory.retained_garbage.
Print Assumptions TypedWorkerOriginMemory.substituted_safe.
Print Assumptions TypedWorkerOriginMemory.substituted_fields.
Print Assumptions TypedWorkerOriginMemory.hidden_partial.
