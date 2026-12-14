(** Normal lean memories have allowance zero, independently of their proof
    size and literal sort labels. Their substituted memories normalize at
    the substitution rank. Output-field coverage is a separate obligation. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory MemoryPruning
  PositiveNormalizationMemoryReduction PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds PositiveNormalizationReadback NormalizationReadbackScripts
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedGradeSupport
  NormalTypeEnvironments NormalizedMemorySafety NormalizedMemoryFields
  NormalizedMemorySubstitution NormalizedMemoryDescent NormalizedEnvironmentAllowance
  NormalizedMemoryMetadata NormalizedTypingMemory NormalizedLeanMemory.
Module NormalizedLeanSafety.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence.PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedGradeSupport.NormalizedGradeSupport NormalTypeEnvironments.NormalTypeEnvironments
  NormalizedMemorySafety.NormalizedMemorySafety NormalizedMemoryFields.NormalizedMemoryFields
  NormalizedMemorySubstitution.NormalizedMemorySubstitution NormalizedMemoryDescent.NormalizedMemoryDescent
  NormalizedEnvironmentAllowance.NormalizedEnvironmentAllowance
  NormalizedMemoryMetadata.NormalizedMemoryMetadata NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedLeanMemory.NormalizedLeanMemory.

Fixpoint context_budget {n G} (W:@wf n G):nat:=
  match W with wf_empty=>0 |wf_extend _ _ a P _=>Nat.max a (typing_budget P) end
with typing_budget {n G t T} (P:@typ n G t T):nat:=
  match P with
  | typ_sort _ i W=>Nat.max i (context_budget W)
  | typ_variable _ _ W=>context_budget W
  | typ_product _ _ _ _ _ a b PA _ PB=>
      Nat.max (Nat.max (S a) b) (Nat.max (typing_budget PA) (typing_budget PB))
  | typ_lambda _ _ _ _ _ _ a b PAnn _ PA PB _ Pt=>
      Nat.max (Nat.max (S a) b) (Nat.max (typing_budget PAnn)
        (Nat.max (typing_budget PA) (Nat.max (typing_budget PB) (typing_budget Pt))))
  | typ_application _ _ _ _ _ _ _ _ a b _ Pf Pu PUN PA PB PC _ _ _=>
      Nat.max (Nat.max (S a) b) (Nat.max (typing_budget Pf) (Nat.max (typing_budget Pu)
        (Nat.max (typing_budget PUN) (Nat.max (typing_budget PA) (Nat.max (typing_budget PB) (typing_budget PC))))))
  end.

Theorem budget_supported :
  (forall n (G:Ctx nat n) (W:wf G) R,context_budget W<=R -> wf_supported R W) /\
  (forall n (G:Ctx nat n) t T (P:typ G t T) R,typing_budget P<=R -> typ_supported R P).
Proof.
  apply judgment_induction;intros;cbn [context_budget typing_budget wf_supported typ_supported] in *;
    repeat rewrite Nat.max_lub_iff in *;intuition eauto.
Qed.

Theorem pruned_safe n (m p:memory n) : MemoryPruning.MemoryPruning.pruning m p ->
  forall (G:Ctx nat n) R,Safe p G R -> Safe m G R.
Proof.
  intro H;induction H;intros G R HS;try exact HS.
  - destruct HS as [HT [N [d [ER [HA HB]]]]];split.
    + cbn [erase] in *;rewrite (MemoryPruning.MemoryPruning.erasure _ _ _ H),
        (MemoryPruning.MemoryPruning.erasure _ _ _ H0);exact HT.
    + exists N,d;split;[rewrite (MemoryPruning.MemoryPruning.erasure _ _ _ H);exact ER|].
      split;[apply IHpruning1|apply IHpruning2];assumption.
  - destruct HS as [HT [N [d [ER [HA HB]]]]];split.
    + cbn [erase] in *;rewrite (MemoryPruning.MemoryPruning.erasure _ _ _ H),
        (MemoryPruning.MemoryPruning.erasure _ _ _ H0);exact HT.
    + exists N,d;split;[rewrite (MemoryPruning.MemoryPruning.erasure _ _ _ H);exact ER|].
      split;[apply IHpruning1|apply IHpruning2];assumption.
  - destruct HS as [HT [HF HU]];split.
    + cbn [erase] in *;rewrite (MemoryPruning.MemoryPruning.erasure _ _ _ H),
        (MemoryPruning.MemoryPruning.erasure _ _ _ H0);exact HT.
    + split;[apply IHpruning1|apply IHpruning2];assumption.
  - destruct HS as [HT [HF HU]];split.
    + cbn [erase] in *;rewrite (MemoryPruning.MemoryPruning.erasure _ _ _ H);exact HT.
    + split;[apply IHpruning1|apply IHpruning2];assumption.
  - apply IHpruning;exact (proj1 (proj2 HS)).
Qed.

Theorem quiet_zero n (m:memory n) : quiet m -> forall (G:Ctx nat n) R,Safe m G R -> Safe m G 0.
Proof.
  induction m;intros HQ G R HS.
  all:pose proof (proj1 (quiet_parts _ _) HQ) as [HN HM].
  all:destruct HS as [[T [P HP]] HS];split.
  all:try solve [exists T,P;rewrite (normal_zero _ _ _ _ P HN);lia].
  - exact I.
  - destruct HS as [N [d [ER [HA HB]]]];cbn [quiet] in HQ;exists N,d;split;[exact ER|].
    split;[exact (IHm1 (proj1 HQ) G R HA)|exact (IHm2 (proj2 HQ) (G&N) R HB)].
  - exact I.
  - destruct HS as [N [d [ER [HA HB]]]];cbn [quiet] in HQ;exists N,d;split;[exact ER|].
    split;[exact (IHm1 (proj1 HQ) G R HA)|exact (IHm2 (proj2 HQ) (G&N) R HB)].
  - destruct HS as [HF HU];cbn [quiet] in HQ;split;
      [exact (IHm1 (proj1 HQ) G R HF)|exact (IHm2 (proj1 (proj2 HQ)) G R HU)].
  - destruct HS as [HF HU];cbn [quiet] in HQ;split;
      [exact (IHm1 (proj1 HQ) G R HF)|exact (IHm2 (proj2 HQ) G R HU)].
Qed.

Theorem lean_zero n (G:Ctx nat n) t T (P:typ G t T) : normalb t=true -> Safe (lean P) G 0.
Proof.
  intro HN;apply (quiet_zero _ _ (lean_quiet _ _ _ _ P HN) G (typing_budget P)).
  apply (pruned_safe _ _ _ (lean_pruned _ _ _ _ P)).
  apply (proj2 fields_safe _ _ _ _ P),(proj2 budget_supported);reflexivity.
Qed.

Theorem replaced_safe r k n (G:Ctx nat k) (D:Ctx nat n) t T (P:typ G t T) (mu:Fin k->memory n) :
  normalb t=true -> wf D -> Environment r G D (fun i=>erase (mu i)) ->
  (forall i,Safe (mu i) D 0) -> Safe (memory_replace mu (lean P)) D r.
Proof.
  intros HN WD E HI;change (Safe (memory_replace mu (lean P)) D (Nat.max 0 r)).
  eapply safe_replacement;[exact WD|exact (normal_raw_environment _ _ _ _ _ _ E)| |exact HI|apply lean_zero,HN].
  exact (normal_images r 0 _ _ _ _ _ (context_of_typ P) WD E).
Qed.

Corollary replaced_normal r k n (G:Ctx nat k) (D:Ctx nat n) t T (P:typ G t T) (mu:Fin k->memory n) :
  normalb t=true -> wf D -> Environment r G D (fun i=>erase (mu i)) ->
  (forall i,Safe (mu i) D 0) ->
  memory_normal (memory_rounds (S r) (memory_replace mu (lean P)))=true.
Proof. intros HN WD E HI;apply (rounds_normal _ _ _ D),(replaced_safe _ _ _ _ _ _ _ P _ HN WD E HI). Qed.

Theorem replaced_bound r k n (G:Ctx nat k) (D:Ctx nat n) t T (P:typ G t T) (mu:Fin k->memory n) M K v :
  normalb t=true -> wf D -> Environment r G D (fun i=>erase (mu i)) ->
  (forall i,Safe (mu i) D 0) -> memory_nodes (lean P)<=M -> 1<=K ->
  (forall i,memory_nodes (mu i)<=K) -> memory_reduces n (memory_replace mu (lean P)) v ->
  memory_nodes v<=tower (S r) (2*(M*K)+2).
Proof.
  intros HN WD E HI HM HK HImages HV.
  eapply Nat.le_trans.
  - exact (normal_form_bounds_reduct _ _ _ _ (memory_rounds_reduces _ _ _)
      (replaced_normal _ _ _ _ _ _ _ P _ HN WD E HI) HV).
  - eapply Nat.le_trans;[apply memory_rounds_nodes|].
    pose proof (memory_replace_nodes _ (lean P) _ mu K HK HImages) as HSize.
    apply tower_monotone;nia.
Qed.
End NormalizedLeanSafety.
Print Assumptions NormalizedLeanSafety.budget_supported.
Print Assumptions NormalizedLeanSafety.pruned_safe.
Print Assumptions NormalizedLeanSafety.quiet_zero.
Print Assumptions NormalizedLeanSafety.lean_zero.
Print Assumptions NormalizedLeanSafety.replaced_normal.
Print Assumptions NormalizedLeanSafety.replaced_bound.
