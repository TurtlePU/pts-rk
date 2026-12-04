(** Binder scopes are retained by shared memory coverage. Unlike constructor
    count, this maximum is unchanged by duplicate or rearranged Keep payloads.
    It supplies the missing scope component of complete local code bounds. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction MemoryPruning MemoryFieldCoverage
  NormalizedMemoryMetadata.
Module MemoryScopeCoverage.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  MemoryPruning.MemoryPruning MemoryFieldCoverage.MemoryFieldCoverage
  NormalizedMemoryMetadata.NormalizedMemoryMetadata.

Fixpoint scopes {n} (m:memory n):nat:=
  match m with
  | MSort _ | MVar _=>n
  | MPi A B | MLam A B=>Nat.max (scopes A) (scopes B)
  | MApp f u | Keep f u=>Nat.max (scopes f) (scopes u)
  end.

Lemma root_scope n (m:memory n) : n<=scopes m.
Proof. induction m;cbn [scopes];lia. Qed.
Lemma scope_nodes n (m:memory n) : scopes m<=n+memory_nodes m.
Proof. induction m;cbn [scopes memory_nodes];lia. Qed.

Lemma pruned_scopes n (m p:memory n) : pruning m p -> scopes m<=scopes p.
Proof. intro H;induction H;cbn [scopes];lia. Qed.
Theorem covered_scopes n (m p:memory n) : covers m p -> scopes m<=scopes p.
Proof.
  intro H;induction H;cbn [scopes];try lia.
  apply pruned_scopes,H.
Qed.

Lemma neutral_application n (f:memory n) : forall u,
  isLambda (erase f)=false -> scopes (memory_apply f u)=Nat.max (scopes f) (scopes u).
Proof.
  induction f;intros u H;cbn [memory_apply erase scopes] in *;try discriminate;try reflexivity.
  rewrite IHf1 by exact H;lia.
Qed.

Theorem quiet_pass_scopes n (m:memory n) : quiet m -> scopes (memory_pass m)=scopes m.
Proof.
  induction m;intro HQ;cbn [quiet] in HQ;cbn [memory_pass scopes];try reflexivity.
  - rewrite IHm1,IHm2 by tauto;reflexivity.
  - rewrite IHm1,IHm2 by tauto;reflexivity.
  - destruct HQ as [HF [HU HL]].
    rewrite neutral_application.
    + rewrite IHm1,IHm2 by assumption;reflexivity.
    + destruct (quiet_descendant _ _ _ (pass_reduces _ m1) HF) as [_ [HE _]].
      now rewrite <-HE.
  - rewrite IHm1,IHm2 by tauto;reflexivity.
Qed.

End MemoryScopeCoverage.
Print Assumptions MemoryScopeCoverage.root_scope.
Print Assumptions MemoryScopeCoverage.scope_nodes.
Print Assumptions MemoryScopeCoverage.pruned_scopes.
Print Assumptions MemoryScopeCoverage.covered_scopes.
Print Assumptions MemoryScopeCoverage.neutral_application.
Print Assumptions MemoryScopeCoverage.quiet_pass_scopes.
