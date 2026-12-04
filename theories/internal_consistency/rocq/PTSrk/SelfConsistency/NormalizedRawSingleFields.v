(** The raw single-substitution instance supplies its memory environment,
    image coverage and full image-field bounds from the actual argument data.
    The argument may be reducible and may normalize to a lambda. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds Runtime.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction PositiveNormalizationMemoryBounds MemoryPruning MemoryFieldCoverage
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizationScriptWorkers NormalFormAlgebra
  NormalizedTypeJudgments NormalizedTypeStructure NormalTypeEnvironments RawTypeSubstitution
  NormalizedRedexAllowance NormalizedMemorySafety NormalizedAllowanceFields NormalizedTypingMemory
  NormalizedFieldStructure NormalizedNeutralSubstitution TypingMemoryCarrier
  NormalizedLeanMemory NormalizedLeanOperations NormalizedLeanSafety NormalizedLeanEnvironments
  NormalizedLeanReadback NormalizedLeanBudgets NormalizedRawFieldBounds.
Module NormalizedRawSingleFields.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds MemoryFieldCoverage.MemoryFieldCoverage
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts NormalizationScriptWorkers.NormalizationScriptWorkers
  NormalFormAlgebra.NormalFormAlgebra NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeStructure.NormalizedTypeStructure NormalTypeEnvironments.NormalTypeEnvironments
  RawTypeSubstitution.RawTypeSubstitution NormalizedRedexAllowance.NormalizedRedexAllowance
  NormalizedMemorySafety.NormalizedMemorySafety NormalizedAllowanceFields.NormalizedAllowanceFields
  NormalizedTypingMemory.NormalizedTypingMemory NormalizedFieldStructure.NormalizedFieldStructure
  TypingMemoryCarrier.TypingMemoryCarrier NormalizedLeanMemory.NormalizedLeanMemory
  NormalizedLeanOperations.NormalizedLeanOperations NormalizedLeanSafety.NormalizedLeanSafety
  NormalizedLeanEnvironments.NormalizedLeanEnvironments NormalizedLeanReadback.NormalizedLeanReadback
  NormalizedLeanBudgets.NormalizedLeanBudgets NormalizedRawFieldBounds.NormalizedRawFieldBounds.

Definition argument_memory {n G u A} (P:@typ n G u A) :=
  memory_rounds (S (allowance P)) (lean P).
Lemma argument_normal n (G:Ctx nat n) u A (P:typ G u A) : memory_normal (argument_memory P)=true.
Proof. apply lean_normal;reflexivity. Qed.
Lemma argument_erasure n (G:Ctx nat n) u A (P:typ G u A) U du :
  readN u du=Some U -> erase (argument_memory P)=U.
Proof.
  intro ER;symmetry;eapply memory_readback;[apply argument_normal|rewrite lean_erasure;exact ER].
Qed.
Lemma lean_safe n (G:Ctx nat n) u A (P:typ G u A) : Safe (lean P) G (allowance P).
Proof. apply (pruned_safe _ _ _ (lean_pruned _ _ _ _ P)),(proj2 allowance_memory);reflexivity. Qed.
Lemma argument_safe n (G:Ctx nat n) u A (P:typ G u A) : Safe (argument_memory P) G 0.
Proof. apply (normal_result_zero _ _ _ _ (allowance P));[apply lean_safe|apply argument_normal]. Qed.
Lemma single_safe_any n (G:Ctx nat n) (W:wf G) m R : Safe m G R ->
  forall i,Safe (single_memory m i) G R.
Proof.
  intros H i;dependent elimination i as [fzero|fsucc i];cbn [single_memory fin_match];[exact H|].
  split;[exists (G!!i),(typ_variable G i W);cbn [allowance];lia|exact I].
Qed.
Lemma single_read_erasure n (m:memory n) u : erase m=u ->
  forall i,erase (single_memory m i)=@push nat 0 n u i.
Proof. intros H i;dependent elimination i;cbn [single_memory push fin_match];auto. Qed.

Lemma single_normal_coverage r n (G:Ctx nat n) A U (P:typ G U A) m :
  memory_normal m=true -> covers (canonical P) m ->
  CoveredImages r (G&A) G (@push nat 0 n U) (single_memory m).
Proof.
  intros HN HC i T Q;dependent elimination i as [fzero|fsucc i].
  - change (typ G U T) in Q.
    change (covers (canonical Q) (memory_rounds (S r)
      (Keep m (memory_replace (single_memory m) (embed (shift A)))))).
    rewrite (canonical_unique _ _ _ _ _ Q P),rounds_keep,(normal_rounds _ _ _ HN).
    eapply cover_trans;[exact HC|apply cover_pruned,MemoryPruning.MemoryPruning.prune_drop,
      MemoryPruning.MemoryPruning.reflexive].
  - change (typ G (var i) T) in Q.
    change (covers (canonical Q) (memory_rounds (S r)
      (Keep (MVar i) (memory_replace (single_memory m) (embed (shift (G!!i))))))).
    rewrite (canonical_unique _ _ _ _ _ Q (typ_variable G i (context_of_typ P))),single_shift.
    assert (HNormal:memory_normal (Keep (MVar i) (embed (G!!i)))=true).
    { cbn [memory_normal];rewrite embedded_normal;exact (proj1 (proj2 judgment_normality _ _ _ _ P) i). }
    rewrite (normal_rounds _ _ _ HNormal);unfold canonical;cbn [lean];rewrite (normal_pass _ _ HNormal);apply reflexive.
Qed.

Theorem single_environment_memory r n (G:Ctx nat n) A u U du a
  (PA:typ G A (𝓤 a)) (Pu:typ G u A) (PUN:typ G U A) :
  normalb A=true -> readN u du=Some U -> a<=r ->
  MemoryEnvironment r (allowance Pu) (G&A) G (@push nat 0 n u) (@push nat 0 n U)
    (single_scripts 0 n du) (single_memory (lean Pu)) (single_memory (argument_memory Pu)).
Proof.
  intros HA ER Har;constructor.
  - exact (single_raw_environment _ _ _ _ _ _ _ _ PA HA Pu PUN ER Har).
  - apply single_read_erasure,lean_erasure.
  - apply single_read_erasure;exact (argument_erasure _ _ _ _ Pu _ _ ER).
  - apply (single_safe_any _ _ (context_of_typ Pu)),lean_safe.
  - apply (single_safe_any _ _ (context_of_typ Pu)),argument_safe.
  - intro i;dependent elimination i;cbn [single_memory fin_match];[apply memory_rounds_reduces|constructor].
  - apply (single_normal_coverage _ _ _ _ _ PUN);[apply argument_normal|].
    exact (readback_coverage _ _ _ _ Pu _ _ _ _ PUN (argument_normal _ _ _ _ Pu) ER).
Qed.

Lemma single_images_bounded n (G:Ctx nat n) A u (Pu:typ G u A) (W:wf G) B :
  typing_fields Pu<=B -> context_fields W<=B -> ImagesBounded G (@push nat 0 n u) B.
Proof.
  intros HP HW i T Q;dependent elimination i as [fzero|fsucc i].
  - change (typ G u T) in Q;change (typing_fields Q<=B).
    rewrite (actual_fields _ _ _ _ _ Pu Q);exact HP.
  - change (typ G (var i) T) in Q;change (typing_fields Q<=B).
    eapply Nat.le_trans;[apply Nat.eq_le_incl;exact (actual_fields _ _ _ _ _ (typ_variable G i W) Q)|].
    eapply Nat.le_trans;[apply NormalizedNeutralSubstitution.NormalizedNeutralSubstitution.variable_fields|exact HW].
Qed.

Theorem single_actual r n (G:Ctx nat n) A u U du a t T V
  (PA:typ G A (𝓤 a)) (Pu:typ G u A) (PUN:typ G U A) (P:typ (G&A) t T)
  (Q:typ G (subst t u) V) : normalb A=true -> readN u du=Some U -> a<=r ->
  typing_fields Q<=Nat.max (typing_fields Pu)
    (tower (S (Nat.max (Nat.max (allowance Pu) (allowance P)) r))
      (2*(memory_nodes (lean P)*memory_nodes (lean Pu))+2)).
Proof.
  intros HA ER Har;pose (W:=context_of_typ Pu).
  pose proof (context_bound _ _ _ _ Pu W) as HW.
  pose (E:=single_environment_memory _ _ _ _ _ _ _ _ PA Pu PUN HA ER Har).
  pose proof (single_images_bounded _ _ _ _ Pu W _ (Nat.le_refl _) HW) as HI.
  assert (HImages:forall i,memory_nodes (single_memory (lean Pu) i)<=memory_nodes (lean Pu)).
  { intro i;dependent elimination i;cbn [single_memory fin_match memory_nodes];[reflexivity|apply memory_nodes_positive]. }
  pose proof (bounded_output r (allowance Pu) (S n) n (G&A) G t T P
    (@push nat 0 n u) (@push nat 0 n U) (single_scripts 0 n du)
    (single_memory (lean Pu)) (single_memory (argument_memory Pu)) W
    (typing_fields Pu) (typing_fields Pu) (memory_nodes (lean P)) (memory_nodes (lean Pu)) V Q
    E HW HI (Nat.le_refl _) (memory_nodes_positive _ _) HImages) as HQ.
  rewrite Nat.max_assoc,Nat.max_id in HQ;exact HQ.
Qed.

Theorem beta_actual n (G:Ctx nat n) Ann body u C
  (P:typ G (app (lam Ann body) u) C) (Q:typ G (subst body u) C) :
  typing_fields Q<=Nat.max (typing_fields P)
    (tower (S (allowance P)) (2*(memory_nodes (lean P)*memory_nodes (lean P))+2)).
Proof.
  remember (typing_fields P) as F eqn:EF.
  remember (memory_nodes (lean P)) as M eqn:EM.
  remember (allowance P) as R eqn:ER.
  dependent elimination P as [typ_application G f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR EC].
  dependent elimination Pf as [typ_lambda G Ann body A B da aN bN PAnn RAnn PAN PBN HNB Pbody].
  pose proof (single_actual a _ G A u U du a body B C PA Pu PUN Pbody Q
    (type_normal _ _ _ _ Pu) HR (Nat.le_refl a)) as HQ.
  assert (HF:typing_fields Pu<=F) by (rewrite EF;cbn [typing_fields];lia).
  assert (HB:memory_nodes (lean Pbody)<=M) by (cbn [lean memory_nodes] in EM;lia).
  assert (HU:memory_nodes (lean Pu)<=M) by (cbn [lean memory_nodes] in EM;lia).
  assert (HA:Nat.max (Nat.max (allowance Pu) (allowance Pbody)) a<=R)
    by (cbn [allowance isLambda] in ER;lia).
  eapply Nat.le_trans;[exact HQ|];apply Nat.max_le_compat;[exact HF|].
  eapply Nat.le_trans with (m:=tower (S (Nat.max (Nat.max (allowance Pu) (allowance Pbody)) a)) (2*(M*M)+2)).
  - apply tower_monotone;nia.
  - apply tower_height_monotone;lia.
Qed.

End NormalizedRawSingleFields.
Print Assumptions NormalizedRawSingleFields.single_environment_memory.
Print Assumptions NormalizedRawSingleFields.single_images_bounded.
Print Assumptions NormalizedRawSingleFields.single_actual.
Print Assumptions NormalizedRawSingleFields.beta_actual.
