(** Substitution safety for every retained memory payload, using only
    auxiliary normal-type environments and their independent rank laws. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizationScriptWorkers
  NormalFormAlgebra NormalizedTypeJudgments NormalizedTypeStructure
  NormalTypeEnvironments NormalizedHereditarySubstitution RawTypeSubstitution
  NormalizedOperationalRanks NormalizedRedexAllowance NormalizedAllowanceSubstitution
  PositiveNormalizationMemory NormalizedMemorySafety.

Module NormalizedMemorySubstitution.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts NormalizationScriptWorkers.NormalizationScriptWorkers
  NormalFormAlgebra.NormalFormAlgebra NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeStructure.NormalizedTypeStructure NormalTypeEnvironments.NormalTypeEnvironments
  NormalizedHereditarySubstitution.NormalizedHereditarySubstitution RawTypeSubstitution.RawTypeSubstitution
  NormalizedOperationalRanks.NormalizedOperationalRanks NormalizedRedexAllowance.NormalizedRedexAllowance
  NormalizedAllowanceSubstitution.NormalizedAllowanceSubstitution
  PositiveNormalizationMemory.PositiveNormalizationMemory NormalizedMemorySafety.NormalizedMemorySafety.

Lemma raw_images_ext q k n (G : Ctx nat k) (D : Ctx nat n) sigma sigma' tau ds :
  (forall i,sigma' i=sigma i) -> RawEnvironment q G D sigma tau ds ->
  RawEnvironment q G D sigma' tau ds.
Proof.
  intros HE [EN ER ET];constructor;[exact EN| |].
  - intro i;rewrite HE;apply ER.
  - intro i;rewrite HE;apply ET.
Qed.

Lemma images_safe_ext q R k n (D : Ctx nat n) (sigma sigma' : Fin k -> Term nat n) :
  (forall i,sigma' i=sigma i) -> ImagesSafe q R D sigma -> ImagesSafe q R D sigma'.
Proof. intros HE ES i;rewrite HE;apply ES. Qed.

Lemma bound_replacement q R k n (G : Ctx nat k) (D : Ctx nat n) t sigma tau ds :
  wf D -> RawEnvironment q G D sigma tau ds -> ImagesSafe q R D sigma ->
  TermBound G t R -> TermBound D (replace sigma t) (Nat.max R q).
Proof.
  intros WD EE ES [T [P HP]].
  destruct (raw_substitution _ _ _ _ P q _ _ _ _ _ WD EE) as [V [EV [Q]]].
  exists V,Q;exact (allowance_replacement _ _ _ _ P q _ _ _ _ _ R WD EE HP ES _ Q).
Qed.

Lemma lifted_memories k n R (sigma : Fin k -> memory n) (D : Ctx nat n) A a
  (PA : typ D A (𝓤 a)) (HA : normalb A=true) :
  (forall i,Safe (sigma i) D R) ->
  forall i,Safe (memory_transpose sigma i) (D & A) R.
Proof.
  intros HM i;dependent elimination i as [fzero|fsucc i].
  - split;[exists (shift A),(typ_variable (D & A) fzero (wf_extend D A a PA HA));cbn [allowance];lia|exact I].
  - apply (safe_weakened _ _ _ _ _ _ PA HA),HM.
Qed.

Theorem safe_replacement k (t : memory k) : forall (G : Ctx nat k) R q n (D : Ctx nat n) sigma tau ds,
  wf D -> RawEnvironment q G D (fun i=>erase (sigma i)) tau ds ->
  ImagesSafe q R D (fun i=>erase (sigma i)) ->
  (forall i,Safe (sigma i) D R) -> Safe t G R ->
  Safe (memory_replace sigma t) D (Nat.max R q).
Proof.
  induction t;intros G R q m D sigma tau ds WD EE ES EM [HT HS].
  all:pose proof (bound_replacement _ _ _ _ _ _ _ _ _ _ WD EE ES HT) as HBound.
  all:rewrite <- erase_replace in HBound;rewrite safe_equation;split;[exact HBound|].
  - exact I.
  - destruct HS as [A [d [ER [HA HB]]]].
    destruct (safe_bound _ _ _ _ HB) as [T [PB HP]].
    destruct (body_domain _ _ _ _ _ PB) as [a PA].
    pose proof (proj1 (proj1 readback_formed _ _ _ _ ER)) as HNA.
    pose proof (normalized_environment _ _ _ _ _ _ EE) as EN.
    destruct (sorted_replacement q _ _ _ _ PA HNA _ _ _ WD EN) as [A' [EA [HA' [PA']]]].
    pose proof (lifted_raw_environment _ _ _ _ _ _ _ _ _ _ _ EE PA HNA EA PA') as EL.
    pose proof (raw_images_ext _ _ _ _ _ _ _ _ _ (erase_transpose _ _ sigma) EL) as EL'.
    pose proof (lifted_images _ _ _ _ _ _ _ _ _ _ _ PA' HA' EE ES) as ESL.
    pose proof (images_safe_ext _ _ _ _ _ _ _ (erase_transpose _ _ sigma) ESL) as ESL'.
    exists A',(transported_script q d (erase t1) (fun i=>erase (sigma i)) ds);split.
    + rewrite erase_replace;eapply transported_readback;[exact ER|exact (raw_environment_reads _ _ _ _ _ _ EE)|exact EA].
    + split;[eapply IHt1;eassumption|].
      eapply IHt2;[exact (wf_extend D A' a PA' HA')|exact EL'|exact ESL'| |exact HB].
      apply (lifted_memories _ _ _ _ _ _ _ PA' HA'),EM.
  - pose proof (safe_mono _ _ _ _ _ (Nat.le_max_l R q) (EM f)) as HM.
    rewrite safe_equation in HM;exact (proj2 HM).
  - destruct HS as [A [d [ER [HA HB]]]].
    destruct (safe_bound _ _ _ _ HB) as [T [PB HP]].
    destruct (body_domain _ _ _ _ _ PB) as [a PA].
    pose proof (proj1 (proj1 readback_formed _ _ _ _ ER)) as HNA.
    pose proof (normalized_environment _ _ _ _ _ _ EE) as EN.
    destruct (sorted_replacement q _ _ _ _ PA HNA _ _ _ WD EN) as [A' [EA [HA' [PA']]]].
    pose proof (lifted_raw_environment _ _ _ _ _ _ _ _ _ _ _ EE PA HNA EA PA') as EL.
    pose proof (raw_images_ext _ _ _ _ _ _ _ _ _ (erase_transpose _ _ sigma) EL) as EL'.
    pose proof (lifted_images _ _ _ _ _ _ _ _ _ _ _ PA' HA' EE ES) as ESL.
    pose proof (images_safe_ext _ _ _ _ _ _ _ (erase_transpose _ _ sigma) ESL) as ESL'.
    exists A',(transported_script q d (erase t1) (fun i=>erase (sigma i)) ds);split.
    + rewrite erase_replace;eapply transported_readback;[exact ER|exact (raw_environment_reads _ _ _ _ _ _ EE)|exact EA].
    + split;[eapply IHt1;eassumption|].
      eapply IHt2;[exact (wf_extend D A' a PA' HA')|exact EL'|exact ESL'| |exact HB].
      apply (lifted_memories _ _ _ _ _ _ _ PA' HA'),EM.
  - destruct HS as [HF HU];split;[eapply IHt1|eapply IHt2];eassumption.
  - destruct HS as [HF HU];split;[eapply IHt1|eapply IHt2];eassumption.
Qed.

Theorem safe_substitution n (G : Ctx nat n) body u A U du a R
  (PU : typ G (erase u) A) (PUN : typ G U A) (PA : typ G A (𝓤 a)) :
  readN (erase u) du=Some U -> Safe body (G & A) R -> Safe u G R ->
  Safe (memory_subst body u) G (Nat.max R a).
Proof.
  intros HR HB HU.
  pose (sigma:=@fin_match (memory n) n u (fun i=>MVar i)).
  assert (HE : forall i,erase (sigma i)=@push nat 0 n (erase u) i).
  { intro i;dependent elimination i;reflexivity. }
  pose proof (single_raw_environment a _ _ _ _ _ _ _ PA (type_normal _ _ _ _ PU)
    PU PUN HR (Nat.le_refl a)) as EE.
  pose proof (raw_images_ext _ _ _ _ _ _ _ _ _ HE EE) as EE'.
  assert (HUr : TypeRank G (erase u) a) by (exists A;split;constructor;assumption).
  pose proof (single_images a R _ _ _ _ _ PU
    (bound_any _ _ _ _ _ PU (safe_bound _ _ _ _ HU)) HUr (Nat.le_refl a)) as ES.
  pose proof (images_safe_ext _ _ _ _ _ _ _ HE ES) as ES'.
  unfold memory_subst;fold sigma.
  eapply safe_replacement;[exact (context_of_typ PU)|exact EE'|exact ES'| |exact HB].
  intro i;dependent elimination i as [fzero|fsucc i].
  - exact HU.
  - split;[exists (G !! i),(typ_variable G i (context_of_typ PU));cbn [allowance];lia|exact I].
Qed.

End NormalizedMemorySubstitution.
Print Assumptions NormalizedMemorySubstitution.bound_replacement.
Print Assumptions NormalizedMemorySubstitution.lifted_memories.
Print Assumptions NormalizedMemorySubstitution.safe_replacement.
Print Assumptions NormalizedMemorySubstitution.safe_substitution.
