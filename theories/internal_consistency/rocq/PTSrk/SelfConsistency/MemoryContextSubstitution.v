(** Substitution through declaration-completed memories. The image condition
    permits the source declaration payload to supply conversion metadata.
    It is preserved by actual capture-avoiding binder lifting. *)
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemorySubstitution MemoryPruning MemoryContextCompletion.

Module MemoryContextSubstitution.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemorySubstitution.PositiveNormalizationMemorySubstitution
  MemoryPruning.MemoryPruning MemoryContextCompletion.MemoryContextCompletion.

Lemma extended_pruning n (H K : Fin n -> memory n) A B :
  (forall i,pruning (H i) (K i)) -> pruning A B ->
  forall i,pruning (extend H A i) (extend K B i).
Proof.
  intros HE HA i;dependent elimination i;cbn [extend fin_match];
    unfold memory_shift;apply MemoryPruning.MemoryPruning.renamed;auto.
Qed.

Theorem completed n (t u : memory n) : pruning t u ->
  forall H K,(forall i,pruning (H i) (K i)) ->
  pruning (complete t H) (complete u K).
Proof.
  intro P;induction P;intros E F HE;cbn [complete];
    constructor;eauto using pruning,extended_pruning.
Qed.

Lemma lifted_renaming n m (rho : Fin n -> Fin m) H K A :
  (forall i,K (rho i)=memory_rename rho (H i)) ->
  forall i,extend K (memory_rename rho A) (weak rho i)=
    memory_rename (weak rho) (extend H A i).
Proof.
  intros HE i;dependent elimination i as [fzero|fsucc i].
  - change (memory_shift (memory_rename rho A)=memory_rename (weak rho) (memory_shift A)).
    unfold memory_shift;rewrite !memory_rename_comp;reflexivity.
  - change (memory_shift (K (rho i))=memory_rename (weak rho) (memory_shift (H i))).
    rewrite HE;unfold memory_shift;rewrite !memory_rename_comp;reflexivity.
Qed.

Theorem renamed n (t : memory n) : forall m rho H K,
  (forall i,K (rho i)=memory_rename rho (H i)) ->
  complete (@memory_rename n m rho t) K=memory_rename rho (complete t H).
Proof.
  induction t;intros m rho H K HE;cbn [memory_rename complete].
  - reflexivity.
  - rewrite (IHt1 m rho H K HE);f_equal;apply IHt2,lifted_renaming,HE.
  - rewrite HE;reflexivity.
  - rewrite (IHt1 m rho H K HE);f_equal;apply IHt2,lifted_renaming,HE.
  - rewrite (IHt1 m rho H K HE),(IHt2 m rho H K HE);reflexivity.
  - rewrite (IHt1 m rho H K HE),(IHt2 m rho H K HE);reflexivity.
Qed.

Lemma replaced_shift n m (sigma : Fin n -> memory m) t :
  memory_replace (memory_transpose sigma) (memory_shift t)=
    memory_shift (memory_replace sigma t).
Proof.
  unfold memory_shift;rewrite memory_replace_rename,memory_rename_replace;reflexivity.
Qed.

Lemma lifted_images n m (sigma tau : Fin n -> memory m) H K A B :
  (forall i,pruning (complete (sigma i) K) (Keep (tau i) (memory_replace tau (H i)))) ->
  pruning A (memory_replace tau B) ->
  forall i,pruning
    (complete (memory_transpose sigma i) (extend K A))
    (Keep (memory_transpose tau i) (memory_replace (memory_transpose tau) (extend H B i))).
Proof.
  intros HE HA i;dependent elimination i as [fzero|fsucc i];
    cbn [memory_transpose extend fin_match].
  - cbn [complete];rewrite replaced_shift;apply prune_keep;[constructor|].
    unfold memory_shift;apply MemoryPruning.MemoryPruning.renamed,HA.
  - change (pruning (complete (memory_rename fsucc (sigma i)) (extend K A))
      (Keep (memory_shift (tau i))
        (memory_replace (memory_transpose tau) (memory_shift (H i))))).
    rewrite replaced_shift.
    rewrite (renamed _ (sigma i) _ fsucc K (extend K A) ltac:(intro j;reflexivity)).
    change (pruning (memory_rename fsucc (complete (sigma i) K))
      (memory_rename fsucc (Keep (tau i) (memory_replace tau (H i))))).
    apply MemoryPruning.MemoryPruning.renamed,HE.
Qed.

Theorem replaced n (t : memory n) : forall m sigma tau H K,
  (forall i,pruning (complete (sigma i) K) (Keep (tau i) (memory_replace tau (H i)))) ->
  pruning (complete (@memory_replace n m sigma t) K)
    (memory_replace tau (complete t H)).
Proof.
  induction t;intros m sigma tau H K HE;cbn [memory_replace complete].
  - constructor.
  - constructor;[apply IHt1,HE|apply IHt2,lifted_images;[exact HE|apply IHt1,HE]].
  - apply HE.
  - constructor;[apply IHt1,HE|apply IHt2,lifted_images;[exact HE|apply IHt1,HE]].
  - constructor;[apply IHt1,HE|apply IHt2,HE].
  - constructor;[apply IHt1,HE|apply IHt2,HE].
Qed.

End MemoryContextSubstitution.
Print Assumptions MemoryContextSubstitution.completed.
Print Assumptions MemoryContextSubstitution.renamed.
Print Assumptions MemoryContextSubstitution.lifted_images.
Print Assumptions MemoryContextSubstitution.replaced.
