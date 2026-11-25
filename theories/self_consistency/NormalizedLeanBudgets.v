(** A common descendant budget is inherited by memory components. Raw and
    normal image environments are related by actual memory reductions; their
    binder extension constructs every new premise. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds NormalizedTypeJudgments NormalizedTypeStructure
  NormalizedTypeRenaming NormalizedTypingMemory NormalizedTypingMemoryUnique NormalizedFieldStructure
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizationScriptWorkers NormalFormAlgebra
  NormalTypeEnvironments RawTypeSubstitution NormalizedMemorySafety NormalizedMemorySubstitution
  NormalizedMemoryDescent NormalizedEnvironmentAllowance NormalizedRedexAllowance NormalizedAllowanceFields
  NormalizedLeanMemory NormalizedLeanOperations NormalizedLeanSafety NormalizedLeanEnvironments
  NormalizedLeanReadback NormalizedLeanTransport TypingMemoryCarrier.
Module NormalizedLeanBudgets.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence.PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeRenaming.NormalizedTypeRenaming NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedTypingMemoryUnique.NormalizedTypingMemoryUnique NormalizedFieldStructure.NormalizedFieldStructure
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts NormalizationScriptWorkers.NormalizationScriptWorkers
  NormalFormAlgebra.NormalFormAlgebra NormalTypeEnvironments.NormalTypeEnvironments
  RawTypeSubstitution.RawTypeSubstitution NormalizedMemorySafety.NormalizedMemorySafety
  NormalizedMemorySubstitution.NormalizedMemorySubstitution NormalizedMemoryDescent.NormalizedMemoryDescent
  NormalizedEnvironmentAllowance.NormalizedEnvironmentAllowance NormalizedRedexAllowance.NormalizedRedexAllowance
  NormalizedAllowanceFields.NormalizedAllowanceFields NormalizedLeanMemory.NormalizedLeanMemory
  NormalizedLeanOperations.NormalizedLeanOperations NormalizedLeanSafety.NormalizedLeanSafety
  NormalizedLeanEnvironments.NormalizedLeanEnvironments NormalizedLeanReadback.NormalizedLeanReadback
  NormalizedLeanTransport.NormalizedLeanTransport TypingMemoryCarrier.TypingMemoryCarrier.

Definition Bounded {n} (t:memory n) B : Prop :=forall v,memory_reduces n t v -> memory_nodes v<=B.
Lemma bounded_root n (t:memory n) B : Bounded t B -> memory_nodes t<=B.
Proof. intro H;apply H;constructor. Qed.
Lemma bounded_normal n (t v:memory n) B : memory_reduces n t v -> memory_normal v=true ->
  memory_nodes v<=B -> Bounded t B.
Proof. intros HR HN HB p HP;eapply Nat.le_trans;[exact (normal_form_bounds_reduct _ _ _ _ HR HN HP)|exact HB]. Qed.
Lemma bounded_reduct n (t v:memory n) B : Bounded t B -> memory_reduces n t v -> Bounded v B.
Proof. intros HB HR p HP;apply HB;eapply rtc_trans;eassumption. Qed.
Lemma bounded_pi n (A:memory n) B K : Bounded (MPi A B) K -> Bounded A K /\ Bounded B K.
Proof.
  intro H;split;intros v HV.
  - pose proof (H (MPi v B) (reduces_pi _ _ _ _ _ HV (rtc_refl _ _)));cbn [memory_nodes] in H0;lia.
  - pose proof (H (MPi A v) (reduces_pi _ _ _ _ _ (rtc_refl _ _) HV));cbn [memory_nodes] in H0;lia.
Qed.
Lemma bounded_lam n (A:memory n) b K : Bounded (MLam A b) K -> Bounded A K /\ Bounded b K.
Proof.
  intro H;split;intros v HV.
  - pose proof (H (MLam v b) (reduces_lam _ _ _ _ _ HV (rtc_refl _ _)));cbn [memory_nodes] in H0;lia.
  - pose proof (H (MLam A v) (reduces_lam _ _ _ _ _ (rtc_refl _ _) HV));cbn [memory_nodes] in H0;lia.
Qed.
Lemma bounded_app n (f u:memory n) K : Bounded (MApp f u) K -> Bounded f K /\ Bounded u K.
Proof.
  intro H;split;intros v HV.
  - pose proof (H (MApp v u) (reduces_app _ _ _ _ _ HV (rtc_refl _ _)));cbn [memory_nodes] in H0;lia.
  - pose proof (H (MApp f v) (reduces_app _ _ _ _ _ (rtc_refl _ _) HV));cbn [memory_nodes] in H0;lia.
Qed.
Lemma bounded_keep n (t g:memory n) K : Bounded (Keep t g) K -> Bounded t K /\ Bounded g K.
Proof.
  intro H;split;intros v HV.
  - pose proof (H (Keep v g) (reduces_keep _ _ _ _ _ HV (rtc_refl _ _)));cbn [memory_nodes] in H0;lia.
  - pose proof (H (Keep t v) (reduces_keep _ _ _ _ _ (rtc_refl _ _) HV));cbn [memory_nodes] in H0;lia.
Qed.

Record MemoryEnvironment r R {k n} (G:Ctx nat k) (D:Ctx nat n) sigma tau ds
  (mu nu:Fin k->memory n) : Prop := {
  raw_environment : RawEnvironment r G D sigma tau ds;
  raw_erasure : forall i,erase (mu i)=sigma i;
  normal_erasure : forall i,erase (nu i)=tau i;
  raw_safe : forall i,Safe (mu i) D R;
  normal_safe : forall i,Safe (nu i) D 0;
  image_reductions : forall i,memory_reduces n (mu i) (nu i);
  image_coverage : CoveredImages r G D tau nu
}.

Theorem lifted_environment_memory r R k n (G:Ctx nat k) (D:Ctx nat n) sigma tau ds mu nu A A' a
  (PA:typ G A (𝓤 a)) (PA':typ D A' (𝓤 a)) :
  MemoryEnvironment r R G D sigma tau ds mu nu -> normalb A=true -> normalb A'=true ->
  replace_nf r A tau=Some A' ->
  MemoryEnvironment r R (G&A) (D&A') (transpose sigma) (transpose tau) (lift_scripts ds)
    (memory_transpose mu) (memory_transpose nu).
Proof.
  intros [E HE HEN HS HSN HI HC] HA HA' EA;constructor.
  - exact (lifted_raw_environment _ _ _ _ _ _ _ _ _ _ _ E PA HA EA PA').
  - apply transpose_erasure,HE.
  - apply transpose_erasure,HEN.
  - apply (lifted_memories _ _ _ _ _ _ _ PA' HA'),HS.
  - apply (lifted_memories _ _ _ _ _ _ _ PA' HA'),HSN.
  - apply lifted_reductions,HI.
  - exact (lifted_coverage _ _ _ _ _ _ _ _ _ _ PA PA' HA HA'
      (normalized_environment _ _ _ _ _ _ E) EA HEN HSN HC).
Qed.

Theorem raw_input_safe r R k n (G:Ctx nat k) (D:Ctx nat n) t T (P:typ G t T)
  sigma tau ds mu nu : wf D -> MemoryEnvironment r R G D sigma tau ds mu nu ->
  Safe (memory_replace mu (lean P)) D (Nat.max (Nat.max R (allowance P)) r).
Proof.
  intros WD [E HE HEN HS HSN HI HC].
  pose (E':=raw_images_ext _ _ _ _ _ _ _ _ _ HE E).
  assert (HImages:forall i,Safe (mu i) D (Nat.max R (allowance P)))
    by (intro i;apply (safe_mono _ _ _ R _ (Nat.le_max_l _ _)),HS).
  eapply safe_replacement;[exact WD|exact E'| |exact HImages|].
  - apply (raw_images _ _ _ _ _ _ _ _ _ (context_of_typ P) WD E').
    intro i;apply safe_bound,HImages.
  - apply (pruned_safe _ _ _ (lean_pruned _ _ _ _ P)),(proj2 allowance_memory),Nat.le_max_r.
Qed.
Corollary raw_input_normal r R k n (G:Ctx nat k) (D:Ctx nat n) t T (P:typ G t T)
  sigma tau ds mu nu : wf D -> MemoryEnvironment r R G D sigma tau ds mu nu ->
  memory_normal (memory_rounds (S (Nat.max (Nat.max R (allowance P)) r)) (memory_replace mu (lean P)))=true.
Proof. intros WD E;apply (rounds_normal _ _ _ D);exact (raw_input_safe _ _ _ _ _ _ _ _ P _ _ _ _ _ WD E). Qed.

Theorem normal_fields r R k n (G:Ctx nat k) (D:Ctx nat n) t T N TN
  (P:typ G t T) (PN:typ G N TN) sigma tau ds mu nu dt v V (Q:typ D v V) (WD:wf D) B :
  MemoryEnvironment r R G D sigma tau ds mu nu -> readN t dt=Some N ->
  Bounded (memory_replace mu (lean P)) B -> context_fields WD<=B ->
  replace_nf r N tau=Some v -> typing_fields Q<=B.
Proof.
  intros E ER HB HW EV.
  pose proof (raw_input_normal _ _ _ _ _ _ _ _ P _ _ _ _ _ WD E) as HM.
  destruct E as [E HE HEN HS HSN HI HC].
  apply (composed_fields _ _ _ _ _ _ _ _ _ P PN _ _ _ _ _ _ _ Q WD B ER
    (normalized_environment _ _ _ _ _ _ E) HEN HSN HC HI HM HW).
  - apply HB,memory_rounds_reduces.
  - exact EV.
Qed.

Definition ImagesBounded {k n} (D:Ctx nat n) (sigma:Fin k->Term nat n) B : Prop :=
  forall i T (Q:typ D (sigma i) T),typing_fields Q<=B.
Lemma actual_fields n (G:Ctx nat n) t T U (P:typ G t T) (Q:typ G t U) : typing_fields Q=typing_fields P.
Proof. exact (proj1 (proj2 (proj2 unique _ _ _ _ Q _ P))). Qed.
Theorem lifted_field_images r k n (G:Ctx nat k) (D:Ctx nat n) sigma tau ds A a
  (PA:typ D A (𝓤 a)) (HA:normalb A=true) B : RawEnvironment r G D sigma tau ds ->
  ImagesBounded D sigma B -> typing_fields PA<=B -> ImagesBounded (D&A) (transpose sigma) B.
Proof.
  intros E HI HP i T Q;dependent elimination i as [fzero|fsucc i].
  - change (typ (D&A) (var fzero) T) in Q.
    change (typing_fields Q<=B).
    rewrite (actual_fields _ _ _ _ _ (typ_variable (D&A) fzero (wf_extend D A a PA HA)) Q).
    pose proof (NormalizedClassifierFields.NormalizedClassifierFields.subject_fields _ _ _ _ PA);pose proof (nodes_positive A).
    change (Nat.max 1 (Nat.max (nodes (shift A)) (typing_fields PA))<=B).
    unfold shift;rewrite nodes_rename;lia.
  - destruct (raw_environment_typed _ _ _ _ _ _ E i) as [V [EV [P]]].
    change (typ (D&A) (shift (sigma i)) T) in Q.
    change (typing_fields Q<=B).
    rewrite (actual_fields _ _ _ _ _ (weakened _ _ _ _ P _ _ PA HA) Q).
    apply weakened_fields;[apply HI|exact HP].
Qed.

Lemma replaced_root k n (G:Ctx nat k) t T (P:typ G t T) (mu:Fin k->memory n) sigma B :
  (forall i,erase (mu i)=sigma i) -> Bounded (memory_replace mu (lean P)) B ->
  nodes (replace sigma t)<=B.
Proof.
  intros HE HB;pose proof (erase_nodes _ (memory_replace mu (lean P))) as H.
  rewrite erase_replace,lean_erasure in H.
  assert (ER:replace (fun i=>erase (mu i)) t=replace sigma t) by (apply replace_ext;exact HE).
  rewrite ER in H;eapply Nat.le_trans;[exact H|apply bounded_root,HB].
Qed.
Lemma lean_type_erasure n (G:Ctx nat n) t T (P:typ G t T) : erase (type_payload (lean P))=T.
Proof. destruct P;cbn [lean type_payload erase];rewrite ?erase_embed,?lean_erasure;reflexivity. Qed.
Lemma bounded_payload k n (G:Ctx nat k) t T (P:typ G t T) (mu:Fin k->memory n) B :
  Bounded (memory_replace mu (lean P)) B -> Bounded (memory_replace mu (type_payload (lean P))) B.
Proof. destruct P;intro H;exact (proj2 (bounded_keep _ _ _ _ H)). Qed.
Lemma normal_payload k n (G:Ctx nat k) t T (P:typ G t T) (mu:Fin k->memory n) h :
  memory_normal (memory_rounds h (memory_replace mu (lean P)))=true ->
  memory_normal (memory_rounds h (memory_replace mu (type_payload (lean P))))=true.
Proof.
  destruct P;cbn [lean type_payload memory_replace];rewrite rounds_keep;cbn [memory_normal];
    rewrite andb_true_iff;tauto.
Qed.
Theorem replaced_type_bound r R k n (G:Ctx nat k) (D:Ctx nat n) t T (P:typ G t T)
  sigma tau ds mu nu (WD:wf D) B V :
  MemoryEnvironment r R G D sigma tau ds mu nu -> Bounded (memory_replace mu (lean P)) B ->
  replace_nf r T tau=Some V -> nodes V<=B.
Proof.
  intros E HB EV.
  pose proof (raw_input_normal _ _ _ _ _ _ _ _ P _ _ _ _ _ WD E) as HM.
  pose proof (normal_payload _ _ _ _ _ P _ _ HM) as HMP.
  destruct E as [E HE HEN HS HSN HI HC].
  pose proof (transported_readback r _ _ (quote T) T T sigma tau ds V
    (proj2 (quote_normal _ _ (type_normal _ _ _ _ P))) (raw_environment_reads _ _ _ _ _ _ E) EV) as ER.
  assert (EE:erase (memory_replace mu (type_payload (lean P)))=replace sigma T).
  { rewrite erase_replace,lean_type_erasure;apply replace_ext,HE. }
  rewrite <-EE in ER;rewrite (memory_readback _ _ _ _ _ HMP ER).
  eapply Nat.le_trans;[apply erase_nodes|].
  apply (bounded_payload _ _ _ _ _ P _ B HB),memory_rounds_reduces.
Qed.

End NormalizedLeanBudgets.
Print Assumptions NormalizedLeanBudgets.bounded_pi.
Print Assumptions NormalizedLeanBudgets.bounded_app.
Print Assumptions NormalizedLeanBudgets.lifted_environment_memory.
Print Assumptions NormalizedLeanBudgets.raw_input_normal.
Print Assumptions NormalizedLeanBudgets.normal_fields.
Print Assumptions NormalizedLeanBudgets.lifted_field_images.
Print Assumptions NormalizedLeanBudgets.replaced_type_bound.
