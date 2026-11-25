(** A memory environment retains substituted variable-type fields. Fresh
    binder images may remain bare variables: their declaration memory comes
    from the input type payload, not a copy of the target context proof. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemorySubstitution PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds MemoryPruning MemoryFieldCoverage MemoryNormalCoverage
  PositiveNormalizationReadback NormalizationReadbackScripts NormalFormAlgebra NormalFormRenaming
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypeRenaming NormalTypeEnvironments
  NormalizedMemorySafety NormalizedMemorySubstitution NormalizedMemoryDescent TypingMemoryCarrier
  NormalizedLeanMemory NormalizedLeanRenaming NormalizedLeanSafety NormalizedLeanOperations.
Module NormalizedLeanEnvironments.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemorySubstitution.PositiveNormalizationMemorySubstitution
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  MemoryFieldCoverage.MemoryFieldCoverage MemoryNormalCoverage.MemoryNormalCoverage
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalFormAlgebra.NormalFormAlgebra NormalFormRenaming.NormalFormRenaming
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeRenaming.NormalizedTypeRenaming NormalTypeEnvironments.NormalTypeEnvironments
  NormalizedMemorySafety.NormalizedMemorySafety NormalizedMemorySubstitution.NormalizedMemorySubstitution
  NormalizedMemoryDescent.NormalizedMemoryDescent TypingMemoryCarrier.TypingMemoryCarrier
  NormalizedLeanMemory.NormalizedLeanMemory NormalizedLeanRenaming.NormalizedLeanRenaming
  NormalizedLeanSafety.NormalizedLeanSafety NormalizedLeanOperations.NormalizedLeanOperations.

Lemma environment_ext r k n (G:Ctx nat k) (D:Ctx nat n) sigma tau :
  (forall i,tau i=sigma i) -> Environment r G D sigma -> Environment r G D tau.
Proof.
  intros HE [HN HT HL];constructor.
  - intro i;rewrite HE;apply HN.
  - intro i;destruct (HT i) as [T [ET PT]];exists T;split.
    + unfold replace_nf in *;erewrite replace_form_ext;[exact ET|exact HE].
    + rewrite HE;exact PT.
  - intro i;rewrite HE;apply HL.
Qed.
Lemma transpose_erasure k n (mu:Fin k->memory n) sigma :
  (forall i,erase (mu i)=sigma i) ->
  forall i,erase (memory_transpose mu i)=transpose sigma i.
Proof.
  intros HE i;rewrite erase_transpose;dependent elimination i;cbn [transpose fin_match];
    [reflexivity|rewrite HE;reflexivity].
Qed.
Lemma transpose_normal k n (mu:Fin k->memory n) :
  (forall i,memory_normal (mu i)=true) ->
  forall i,memory_normal (memory_transpose mu i)=true.
Proof.
  intros H i;dependent elimination i;cbn [memory_transpose fin_match];[reflexivity|].
  unfold memory_shift;rewrite normal_rename_memory;apply H.
Qed.

Lemma embed_pruned_lean n (G:Ctx nat n) t T (P:typ G t T) :
  MemoryPruning.MemoryPruning.pruning (embed t) (lean P).
Proof.
  pose proof (MemoryPruning.MemoryPruning.embedded_erasure _ (lean P)) as H.
  rewrite lean_erasure in H;exact H.
Qed.
Lemma embedded_replaced_normal r k n (G:Ctx nat k) (D:Ctx nat n) t T (P:typ G t T) mu sigma :
  normalb t=true -> wf D -> Environment r G D sigma ->
  (forall i,erase (mu i)=sigma i) -> (forall i,Safe (mu i) D 0) ->
  memory_normal (memory_rounds (S r) (memory_replace mu (embed t)))=true.
Proof.
  intros HN WD E HE HS;apply (rounds_normal _ _ _ D).
  eapply pruned_safe.
  - apply MemoryPruning.MemoryPruning.replaced;[apply embed_pruned_lean|intro i;apply MemoryPruning.MemoryPruning.reflexive].
  - exact (replaced_safe r _ _ _ _ _ _ P mu HN WD (environment_ext _ _ _ _ _ _ _ HE E) HS).
Qed.
Lemma replaced_erasure r k n (t:Term nat k) (sigma:Fin k->Term nat n) (mu:Fin k->memory n) v h :
  normalb t=true -> (forall i,normalb (sigma i)=true) ->
  (forall i,erase (mu i)=sigma i) -> replace_nf r t sigma=Some v ->
  memory_normal (memory_rounds h (memory_replace mu (embed t)))=true ->
  v=erase (memory_rounds h (memory_replace mu (embed t))).
Proof.
  intros HN HS HE EV HM;eapply memory_readback;[exact HM|].
  rewrite erase_replace,erase_embed.
  assert (E:replace (fun i=>erase (mu i)) t=replace sigma t) by (apply replace_ext;exact HE).
  rewrite E;exact (replacement_readback _ _ _ _ _ _ HN HS EV).
Qed.
Lemma canonical_covered n (G:Ctx nat n) t T (P:typ G t T) M :
  covers (lean P) M -> memory_normal M=true -> covers (canonical P) M.
Proof.
  intros HC HN;unfold canonical;rewrite <-(normal_pass _ _ HN);apply passed,HC.
Qed.

Definition resource {k n} (G:Ctx nat k) (mu:Fin k->memory n) i :=
  Keep (mu i) (memory_replace mu (embed (G!!i))).
Definition CoveredImages r {k n} (G:Ctx nat k) (D:Ctx nat n)
  (sigma:Fin k->Term nat n) (mu:Fin k->memory n) : Prop :=
  forall i T (Q:typ D (sigma i) T),
    covers (canonical Q) (memory_rounds (S r) (resource G mu i)).

Lemma shifted_replacement k n (t:Term nat k) (mu:Fin k->memory n) :
  memory_replace (memory_transpose mu) (embed (shift t))=
  memory_shift (memory_replace mu (embed t)).
Proof.
  unfold shift,memory_shift;rewrite <-embedded_rename,memory_replace_rename,memory_rename_replace.
  reflexivity.
Qed.
Lemma lifted_old_resource k n (G:Ctx nat k) (mu:Fin k->memory n) A i :
  resource (G&A) (memory_transpose mu) (fsucc i)=memory_shift (resource G mu i).
Proof.
  unfold resource;cbn [index memory_transpose fin_match];rewrite shifted_replacement;reflexivity.
Qed.

Theorem lifted_coverage r k n (G:Ctx nat k) (D:Ctx nat n) sigma mu A A' a
  (PA:typ G A (𝓤 a)) (PA':typ D A' (𝓤 a)) :
  normalb A=true -> normalb A'=true -> Environment r G D sigma ->
  replace_nf r A sigma=Some A' ->
  (forall i,erase (mu i)=sigma i) -> (forall i,Safe (mu i) D 0) ->
  CoveredImages r G D sigma mu ->
  CoveredImages r (G&A) (D&A') (transpose sigma) (memory_transpose mu).
Proof.
  intros HA HA' E EA HE HS HC i T Q;dependent elimination i as [fzero|fsucc i].
  - pose (W':=wf_extend D A' a PA' HA').
    rewrite (canonical_unique _ _ _ _ _ Q (typ_variable (D&A') fzero W')).
    assert (HN:memory_normal (memory_rounds (S r) (memory_replace mu (embed A)))=true)
      by (exact (embedded_replaced_normal _ _ _ _ _ _ _ PA _ _ HA (context_of_typ PA') E HE HS)).
    pose proof (replaced_erasure r _ _ A sigma mu A' (S r) HA
      (environment_normal _ _ _ _ E) HE EA HN) as ER.
    unfold resource;cbn [index memory_transpose fin_match];rewrite shifted_replacement,rounds_keep.
    unfold memory_shift;rewrite rounds_rename,(normal_rounds _ (MVar fzero) (S r) eq_refl).
    change (covers (canonical (typ_variable (D&A') fzero W'))
      (Keep (MVar fzero) (memory_rename fsucc (memory_rounds (S r) (memory_replace mu (embed A)))))).
    apply canonical_covered.
    + change (covers (Keep (MVar fzero) (embed (shift A')))
        (Keep (MVar fzero) (memory_rename fsucc (memory_rounds (S r) (memory_replace mu (embed A)))))).
      apply cover_keep;[apply reflexive|].
      unfold shift;rewrite <-embedded_rename,ER;apply MemoryFieldCoverage.MemoryFieldCoverage.renamed,
        cover_pruned,MemoryPruning.MemoryPruning.embedded_erasure.
    + cbn [memory_normal];rewrite normal_rename_memory;exact HN.
  - destruct (environment_typed _ _ _ _ E i) as [V [EV [P]]].
    change (typ (D&A') (shift (sigma i)) T) in Q.
    change (covers (canonical Q) (memory_rounds (S r) (resource (G&A) (memory_transpose mu) (fsucc i)))).
    rewrite (canonical_unique _ _ _ _ _ Q (weakened _ _ _ _ P _ _ PA' HA')).
    rewrite canonical_weakened by (apply (environment_normal _ _ _ _ E)).
    rewrite lifted_old_resource;unfold memory_shift;rewrite rounds_rename;
      apply MemoryFieldCoverage.MemoryFieldCoverage.renamed,HC.
Qed.

Lemma initially_covered r k n (G:Ctx nat k) (D:Ctx nat n) sigma mu :
  (forall i,memory_normal (mu i)=true) ->
  (forall i T (Q:typ D (sigma i) T),covers (canonical Q) (mu i)) ->
  CoveredImages r G D sigma mu.
Proof.
  intros HN HC i T Q;unfold resource;rewrite rounds_keep,(normal_rounds _ _ _ (HN i)).
  eapply cover_trans;[apply HC|apply cover_pruned,MemoryPruning.MemoryPruning.prune_drop,
    MemoryPruning.MemoryPruning.reflexive].
Qed.

Definition single_memory {n} (u:memory n):Fin (S n)->memory n :=fin_match u (fun i=>MVar i).
Lemma single_erasure n (G:Ctx nat n) u A (P:typ G u A) : normalb u=true ->
  forall i,erase (single_memory (canonical P) i)=@push nat 0 n u i.
Proof.
  intros H i;dependent elimination i;cbn [single_memory fin_match push];
    [apply canonical_erasure,H|reflexivity].
Qed.
Lemma single_safe n (G:Ctx nat n) u A (P:typ G u A) : normalb u=true ->
  forall i,Safe (single_memory (canonical P) i) G 0.
Proof.
  intros H i;dependent elimination i as [fzero|fsucc i];cbn [single_memory fin_match];[apply canonical_safe,H|].
  split;[exists (G!!i),(typ_variable G i (context_of_typ P));reflexivity|exact I].
Qed.
Lemma single_normal n (u:memory n) : memory_normal u=true ->
  forall i,memory_normal (single_memory u i)=true.
Proof. intros H i;dependent elimination i;cbn [single_memory fin_match];auto. Qed.
Lemma single_shift n (u:memory n) (t:Term nat n) :
  memory_replace (single_memory u) (embed (shift t))=embed t.
Proof.
  unfold shift;rewrite <-embedded_rename,memory_replace_rename.
  change (memory_replace (fun i=>MVar i) (embed t)=embed t);apply memory_replace_var.
Qed.
Theorem single_coverage r n (G:Ctx nat n) A u (P:typ G u A) : normalb u=true ->
  CoveredImages r (G&A) G (@push nat 0 n u) (single_memory (canonical P)).
Proof.
  intros HU i T Q;dependent elimination i as [fzero|fsucc i].
  - change (typ G u T) in Q.
    change (covers (canonical Q) (memory_rounds (S r)
      (Keep (canonical P) (memory_replace (single_memory (canonical P)) (embed (shift A)))))).
    rewrite (canonical_unique _ _ _ _ _ Q P),rounds_keep,
      (normal_rounds _ _ _ (canonical_normal _ _ _ _ P HU)).
    apply cover_pruned,MemoryPruning.MemoryPruning.prune_drop,MemoryPruning.MemoryPruning.reflexive.
  - change (typ G (var i) T) in Q.
    change (covers (canonical Q) (memory_rounds (S r)
      (Keep (MVar i) (memory_replace (single_memory (canonical P)) (embed (shift (G!!i))))))).
    rewrite (canonical_unique _ _ _ _ _ Q (typ_variable G i (context_of_typ P))),single_shift.
    assert (HN:memory_normal (Keep (MVar i) (embed (G!!i)))=true).
    { cbn [memory_normal];rewrite embedded_normal;exact (proj1 (proj2 judgment_normality _ _ _ _ P) i). }
    rewrite (normal_rounds _ _ _ HN);unfold canonical;cbn [lean];rewrite (normal_pass _ _ HN);apply reflexive.
Qed.

End NormalizedLeanEnvironments.
Print Assumptions NormalizedLeanEnvironments.embedded_replaced_normal.
Print Assumptions NormalizedLeanEnvironments.replaced_erasure.
Print Assumptions NormalizedLeanEnvironments.lifted_coverage.
Print Assumptions NormalizedLeanEnvironments.single_coverage.
