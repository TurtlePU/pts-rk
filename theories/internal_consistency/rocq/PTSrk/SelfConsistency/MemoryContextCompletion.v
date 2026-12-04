(** Retain the current declaration memory at each variable occurrence.
    Under a binder its complete annotation becomes the fresh declaration.
    Existing memory beta then propagates this payload with the argument;
    no new PTS or memory reduction rule is introduced. *)
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemorySubstitution MemoryPruning.

Module MemoryContextCompletion.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemorySubstitution.PositiveNormalizationMemorySubstitution
  MemoryPruning.MemoryPruning.

Definition extend {n} (H : Fin n -> memory n) (A : memory n) :=
  fin_match (memory_shift A) (fun i=>memory_shift (H i)).

Fixpoint complete {n} (t : memory n) : (Fin n -> memory n) -> memory n :=
  match t with
  | MSort a=>fun H=>MSort a
  | MVar i=>fun H=>Keep (MVar i) (H i)
  | MPi A B=>fun H=>MPi (complete A H) (complete B (extend H (complete A H)))
  | MLam A b=>fun H=>MLam (complete A H) (complete b (extend H (complete A H)))
  | MApp f u=>fun H=>MApp (complete f H) (complete u H)
  | Keep t g=>fun H=>Keep (complete t H) (complete g H)
  end.

Theorem erasure n (t : memory n) : forall H,erase (complete t H)=erase t.
Proof. induction t;intros;cbn [complete erase];rewrite ?IHt1,?IHt2;reflexivity. Qed.

Theorem retained n (t : memory n) : forall H,pruning t (complete t H).
Proof.
  induction t;intro H;cbn [complete];try (constructor;auto).
  apply reflexive.
Qed.

Lemma substituted_shift n (A u : memory n) : memory_subst (memory_shift A) u=A.
Proof.
  unfold memory_subst,memory_shift;rewrite memory_replace_rename.
  change (memory_replace (fun i=>MVar i) A=A);apply memory_replace_var.
Qed.

Theorem bound_variable_substitution n (H : Fin n -> memory n) A u :
  memory_subst (complete (MVar fzero) (extend H A)) u=Keep u A.
Proof.
  cbn [complete extend fin_match];unfold memory_subst at 1;
    cbn [memory_replace fin_match];fold (memory_subst (memory_shift A) u).
  rewrite substituted_shift;reflexivity.
Qed.

Theorem beta_retains_annotation n (H : Fin n -> memory n) A u :
  memory_apply (complete (MLam A (MVar fzero)) H) u=
    Keep (Keep (Keep (Keep u (complete A H)) (complete A H)) u) (MSort 0).
Proof.
  change (Keep (Keep (Keep
    (memory_subst (complete (MVar fzero) (extend H (complete A H))) u)
    (complete A H)) u) (MSort 0)=
    Keep (Keep (Keep (Keep u (complete A H)) (complete A H)) u) (MSort 0)).
  rewrite bound_variable_substitution;reflexivity.
Qed.

End MemoryContextCompletion.
Print Assumptions MemoryContextCompletion.erasure.
Print Assumptions MemoryContextCompletion.retained.
Print Assumptions MemoryContextCompletion.substituted_shift.
Print Assumptions MemoryContextCompletion.bound_variable_substitution.
Print Assumptions MemoryContextCompletion.beta_retains_annotation.
