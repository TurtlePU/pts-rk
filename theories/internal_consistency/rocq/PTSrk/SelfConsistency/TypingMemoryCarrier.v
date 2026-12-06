(** A substituted field carrier must retain the TARGET context as well:
    an empty source environment carries no images from which to bound it.
    Root readback bounds below are not a simulation of the complete auxiliary
    output proof. All context/image bounds are explicit inputs. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Typing Preservation Ranks.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds Morphisms.
From PTSrk.SelfConsistency Require Import PositiveNormalizationReadback NormalizationReadbackScripts
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedGradeSupport
  RawTypeSubstitution NormalizedNativeProfile NormalizedEnvironmentSafety
  NormalizedTypingMemory TypingMemorySubstitution SubstitutedFieldResources
  PositiveNormalizationMemory PositiveNormalizationMemoryTyping
  PositiveNormalizationMemoryReduction PositiveNormalizationMemoryBounds ReadbackTransport.

Module TypingMemoryCarrier.
Import PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedGradeSupport.NormalizedGradeSupport RawTypeSubstitution.RawTypeSubstitution
  NormalizedNativeProfile.NormalizedNativeProfile
  NormalizedEnvironmentSafety.NormalizedEnvironmentSafety
  NormalizedTypingMemory.NormalizedTypingMemory
  TypingMemorySubstitution.TypingMemorySubstitution
  SubstitutedFieldResources.SubstitutedFieldResources
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryTyping.PositiveNormalizationMemoryTyping
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds.

Definition carrier {k n G D t T} (WD : @wf n D) (P : @typ k G t T) sigma :=
  Keep (substituted P sigma) (context_memory WD).

Lemma carrier_erasure k n G D t T (WD : @wf n D) (P : @typ k G t T) sigma :
  erase (carrier WD P sigma)=replace (fun i=>erase (sigma i)) t.
Proof. unfold carrier; cbn [erase]; apply substituted_erasure. Qed.

Theorem carrier_safe r k n G D t T (WD : @wf n D) (P : @typ k G t T)
  (sigma : Fin k -> memory n) tau ds R :
  RawEnvironment r G D (fun i=>erase (sigma i)) tau ds -> r<=R ->
  typ_supported R P -> wf_supported R WD -> (forall i,MemorySafe D (sigma i) R) ->
  MemorySafe D (carrier WD P sigma) R.
Proof.
  intros E HR HP HD HI; unfold carrier; apply keep_safe with (U:=𝓤 0).
  - exact (substituted_raw_safe _ _ _ _ _ _ _ P _ _ _ R WD E HR HP HI).
  - exact (proj1 memory_supported _ _ WD R HD).
  - rewrite (proj1 memory_erasure); constructor; reflexivity.
Qed.

Theorem carrier_normal r k n G D t T (WD : @wf n D) (P : @typ k G t T)
  (sigma : Fin k -> memory n) tau ds R :
  RawEnvironment r G D (fun i=>erase (sigma i)) tau ds -> r<=R ->
  typ_supported R P -> wf_supported R WD -> (forall i,MemorySafe D (sigma i) R) ->
  memory_normal (memory_rounds (S R) (carrier WD P sigma))=true.
Proof.
  intros E HR HP HD HI; destruct (proj1 original_typing _ _ WD) as [ND].
  eapply rank_safe_memory_normal; [exact ND| |].
  - rewrite carrier_erasure; eapply typing_replace; [exact (typed_original _ _ _ _ P)|].
    exact (raw_environment_native _ _ _ _ _ _ _ _ (context_of_typ P) E).
  - exact (carrier_safe _ _ _ _ _ _ _ WD P _ _ _ R E HR HP HD HI).
Qed.

Theorem carrier_descendants r k n G D t T (WD : @wf n D) (P : @typ k G t T)
  (sigma : Fin k -> memory n) tau ds R M v :
  RawEnvironment r G D (fun i=>erase (sigma i)) tau ds -> r<=R ->
  typ_supported R P -> wf_supported R WD -> (forall i,MemorySafe D (sigma i) R) ->
  memory_nodes (typing_memory P)<=M -> memory_nodes (context_memory WD)<=M ->
  1<=M -> (forall i,memory_nodes (sigma i)<=M) ->
  memory_reduces n (carrier WD P sigma) v -> memory_nodes v<=field_cap R (2*M).
Proof.
  intros E HR HP HD HI HM HC HMpos Himages HV.
  destruct (proj1 original_typing _ _ WD) as [ND].
  eapply safe_memory_descendant; [exact ND| | | |exact HV].
  - rewrite carrier_erasure; eapply typing_replace; [exact (typed_original _ _ _ _ P)|].
    exact (raw_environment_native _ _ _ _ _ _ _ _ (context_of_typ P) E).
  - exact (carrier_safe _ _ _ _ _ _ _ WD P _ _ _ R E HR HP HD HI).
  - unfold carrier,substituted; cbn [memory_nodes].
    pose proof (memory_replace_nodes _ (typing_memory P) _ sigma M HMpos Himages); nia.
Qed.

Lemma rounds_keep n k (m p : memory n) :
  memory_rounds k (Keep m p)=Keep (memory_rounds k m) (memory_rounds k p).
Proof. revert m p; induction k; intros; cbn [memory_rounds memory_pass]; auto. Qed.

Lemma memory_readback n (m : memory n) k d v :
  memory_normal (memory_rounds k m)=true -> readN (erase m) d=Some v ->
  v=erase (memory_rounds k m).
Proof.
  intros HN ER.
  assert (EP : readN (erase (memory_rounds k m))
    (quote (erase (memory_rounds k m)))=Some (erase (memory_rounds k m))).
  { apply quote_normal,normal_erase,HN. }
  destruct (ReadbackTransport.ReadbackTransport.forward n (erase m) v d (erase (memory_rounds k m)) ER
    ltac:(rewrite erase_rounds; apply rounds_sound)) as [e [Ee Hbounds]].
  eapply (proj1 script_unique); [exact Ee|exact EP].
Qed.

Lemma kept_readback_bound n (m p : memory n) k d v :
  memory_normal (memory_rounds k (Keep m p))=true -> readN (erase p) d=Some v ->
  nodes v<=memory_nodes (memory_rounds k (Keep m p)).
Proof.
  rewrite rounds_keep; cbn [memory_normal memory_nodes]; rewrite andb_true_iff.
  intros [HM HP] ER; rewrite (memory_readback _ _ _ _ _ HP ER).
  pose proof (erase_nodes _ (memory_rounds k p)); lia.
Qed.

Lemma replaced_type_payload k n G t T (P : @typ k G t T) (sigma : Fin k -> memory n) :
  erase (type_payload (substituted P sigma))=replace (fun i=>erase (sigma i)) T.
Proof.
  assert (E : type_payload (substituted P sigma)=memory_replace sigma (type_payload (typing_memory P))).
  { destruct P; reflexivity. }
  rewrite E,erase_replace,type_payload_erasure; reflexivity.
Qed.

Theorem carrier_type_readback k n G D t T (WD : @wf n D) (P : @typ k G t T)
  (sigma : Fin k -> memory n) K d V :
  memory_normal (memory_rounds K (carrier WD P sigma))=true ->
  readN (replace (fun i=>erase (sigma i)) T) d=Some V ->
  nodes V<=memory_nodes (memory_rounds K (carrier WD P sigma)).
Proof.
  intros HN ER; unfold carrier in *; rewrite rounds_keep in *.
  cbn [memory_normal] in HN; apply andb_true_iff in HN as [HP HC].
  assert (E : exists m p,substituted P sigma=Keep m p).
  { destruct P; repeat eexists. }
  destruct E as [m [p E]].
  pose proof (replaced_type_payload _ _ _ _ _ P sigma) as ET.
  rewrite E in ET; cbn [type_payload] in ET; rewrite <-ET in ER.
  rewrite E in HP; pose proof (kept_readback_bound _ _ _ _ _ _ HP ER) as HV.
  cbn [memory_nodes]; rewrite E; lia.
Qed.

End TypingMemoryCarrier.
Print Assumptions TypingMemoryCarrier.carrier_erasure.
Print Assumptions TypingMemoryCarrier.carrier_safe.
Print Assumptions TypingMemoryCarrier.carrier_normal.
Print Assumptions TypingMemoryCarrier.carrier_descendants.
Print Assumptions TypingMemoryCarrier.rounds_keep.
Print Assumptions TypingMemoryCarrier.memory_readback.
Print Assumptions TypingMemoryCarrier.kept_readback_bound.
Print Assumptions TypingMemoryCarrier.replaced_type_payload.
Print Assumptions TypingMemoryCarrier.carrier_type_readback.
