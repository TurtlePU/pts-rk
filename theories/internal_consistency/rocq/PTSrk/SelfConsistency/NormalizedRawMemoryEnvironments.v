(** Raw variable images retain their substituted type resource. Binder and
    single-substitution instances are constructed, without normal raw images. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryBounds PositiveNormalizationMemoryReduction
  MemoryPruning MemoryFieldCoverage MemoryNormalResults
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizationScriptWorkers
  NormalFormAlgebra NormalTypeEnvironments RawTypeSubstitution NormalizedTypeJudgments
  NormalizedTypeStructure NormalizedTypeRenaming NormalizedLeanMemory NormalizedLeanOperations
  NormalizedLeanEnvironments NormalizedLeanBudgets MemoryMetadataNormalization NormalizedRawMemory.
Module NormalizedRawMemoryEnvironments.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  MemoryPruning.MemoryPruning MemoryFieldCoverage.MemoryFieldCoverage MemoryNormalResults.MemoryNormalResults
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts NormalizationScriptWorkers.NormalizationScriptWorkers
  NormalFormAlgebra.NormalFormAlgebra NormalTypeEnvironments.NormalTypeEnvironments
  RawTypeSubstitution.RawTypeSubstitution NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeStructure.NormalizedTypeStructure NormalizedTypeRenaming.NormalizedTypeRenaming
  NormalizedLeanMemory.NormalizedLeanMemory NormalizedLeanOperations.NormalizedLeanOperations
  NormalizedLeanEnvironments.NormalizedLeanEnvironments NormalizedLeanBudgets.NormalizedLeanBudgets
  MemoryMetadataNormalization.MemoryMetadataNormalization NormalizedRawMemory.NormalizedRawMemory.

Definition RawCoveredImages {k n} (G:Ctx nat k) (D:Ctx nat n)
  (sigma:Fin k->Term nat n) (mu:Fin k->memory n):Prop:=
  forall i T (Q:typ D (sigma i) T) M,cleanup (resource G mu i) M ->covers (raw Q) M.

Theorem single_coverage n (G:Ctx nat n) A u (P:typ G u A):
  RawCoveredImages (G&A) G (@push nat 0 n u) (single_memory (lean P)).
Proof.
  intros i T Q M HM;dependent elimination i as [fzero|fsucc i].
  - change (typ G u T) in Q.
    change (covers (raw Q) M).
    change (cleanup (Keep (lean P) (memory_replace (single_memory (lean P)) (embed (shift A)))) M) in HM.
    destruct (keep_inv _ _ _ _ HM) as [U [V [-> [HU [HV HN]]]]].
    assert (EU:U=raw P) by (symmetry;eapply MemoryMetadataNormalization.MemoryMetadataNormalization.unique;[apply raw_cleanup|exact HU]).
    rewrite EU,(raw_unique _ _ _ _ _ Q P);apply cover_pruned,prune_drop,MemoryPruning.MemoryPruning.reflexive.
  - change (typ G (var i) T) in Q.
    change (covers (raw Q) M).
    change (cleanup (Keep (MVar i) (memory_replace (single_memory (lean P)) (embed (shift (G!!i))))) M) in HM.
    rewrite single_shift in HM.
    pose (V:=Keep (MVar i) (embed (G!!i))).
    assert (HN:memory_normal V=true).
    { unfold V;cbn [memory_normal];rewrite embedded_normal;exact (proj1 (proj2 judgment_normality _ _ _ _ P) i). }
    assert (EM:M=V) by (symmetry;eapply MemoryMetadataNormalization.MemoryMetadataNormalization.unique;
      [apply MemoryMetadataNormalization.MemoryMetadataNormalization.normal_identity,HN|exact HM]).
    rewrite EM,(raw_unique _ _ _ _ _ Q (typ_variable G i (context_of_typ P))),raw_variable.
    apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive.
Qed.

Theorem lifted_coverage r R k n (G:Ctx nat k) (D:Ctx nat n) sigma tau ds mu nu A A' a
  (PA:typ G A (𝓤 a)) (PA':typ D A' (𝓤 a)):
  normalb A=true ->normalb A'=true ->MemoryEnvironment r R G D sigma tau ds mu nu ->
  replace_nf r A tau=Some A' ->RawCoveredImages G D sigma mu ->
  RawCoveredImages (G&A) (D&A') (transpose sigma) (memory_transpose mu).
Proof.
  intros HA HA' E EA HI i T Q M HM;dependent elimination i as [fzero|fsucc i].
  - pose (W':=wf_extend D A' a PA' HA').
    change (typ (D&A') (var fzero) T) in Q.
    change (covers (raw Q) M).
    rewrite (raw_unique _ _ _ _ _ Q (typ_variable (D&A') fzero W')),raw_variable.
    change (cleanup (Keep (MVar fzero)
      (memory_replace (memory_transpose mu) (embed (shift A)))) M) in HM.
    rewrite shifted_replacement in HM.
    destruct (keep_inv _ _ _ _ HM) as [V [N [-> [HV [HN HNormal]]]]].
    rewrite (var_inv _ _ _ HV);apply cover_keep;[apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive|].
    change (covers (embed (shift A')) N).
    pose proof (transported_readback r _ _ (quote A) A A sigma tau ds A'
      (proj2 (quote_normal _ _ HA))
      (raw_environment_reads _ _ _ _ _ _ (raw_environment _ _ _ _ _ _ _ _ _ E)) EA) as ER.
    assert (EE:erase (memory_replace mu (embed A))=replace sigma A).
    { rewrite erase_replace,erase_embed;apply replace_ext;
      exact (NormalizedLeanBudgets.NormalizedLeanBudgets.raw_erasure _ _ _ _ _ _ _ _ _ E). }
    assert (ES:readN (erase (memory_shift (memory_replace mu (embed A))))
      (transported_script r (quote A) A sigma ds)=Some (shift A')).
    { unfold memory_shift,shift;rewrite erase_rename,EE,(proj1 readback_rename),ER;reflexivity. }
    rewrite (normal_readback _ _ _ _ _ HN HNormal ES).
    apply cover_pruned,MemoryPruning.MemoryPruning.embedded_erasure.
  - destruct (raw_environment_typed _ _ _ _ _ _ (raw_environment _ _ _ _ _ _ _ _ _ E) i)
      as [V [EV [P]]].
    change (typ (D&A') (shift (sigma i)) T) in Q.
    change (covers (raw Q) M).
    rewrite (raw_unique _ _ _ _ _ Q (weakened _ _ _ _ P _ _ PA' HA')),raw_weakened.
    change (cleanup (resource (G&A) (memory_transpose mu) (fsucc i)) M) in HM.
    rewrite lifted_old_resource in HM.
    destruct (input_cleanup _ _ _ _ _ _ _ _ (typ_variable G i (context_of_typ PA))
      _ _ _ _ _ (context_of_typ PA') E) as [N HN].
    change (cleanup (resource G mu i) N) in HN.
    assert (EM:M=memory_shift N).
    { eapply MemoryMetadataNormalization.MemoryMetadataNormalization.unique;[exact HM|apply MemoryMetadataNormalization.MemoryMetadataNormalization.renamed,HN]. }
    rewrite EM;apply MemoryFieldCoverage.MemoryFieldCoverage.renamed;apply HI,HN.
Qed.

End NormalizedRawMemoryEnvironments.
Print Assumptions NormalizedRawMemoryEnvironments.single_coverage.
Print Assumptions NormalizedRawMemoryEnvironments.lifted_coverage.
