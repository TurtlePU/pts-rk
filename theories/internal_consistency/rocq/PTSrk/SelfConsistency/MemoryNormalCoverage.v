(** Shared payload coverage is stable at normal memory results. No
    simulation of independently reducing duplicate payloads is assumed. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds MemoryPruning MemoryFieldCoverage NormalizedMemoryMetadata.
Module MemoryNormalCoverage.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence.PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  MemoryFieldCoverage.MemoryFieldCoverage NormalizedMemoryMetadata.NormalizedMemoryMetadata.

Lemma covered_head n (m p:memory n) : covers m p ->
  memory_head_plain p=true -> memory_head_plain m=true.
Proof.
  intro H;induction H;cbn [memory_head_plain];intro HP;try discriminate;auto.
  exact (MemoryPruning.MemoryPruning.head_plain _ _ _ H HP).
Qed.
Theorem covered_normal n (m p:memory n) : covers m p -> memory_normal p=true -> memory_normal m=true.
Proof.
  intro H;induction H;intro HP;cbn [memory_normal] in *;
    repeat rewrite andb_true_iff in *;try tauto.
  - exact (MemoryPruning.MemoryPruning.normal _ _ _ H HP).
  - destruct HP as [[HF HU] HL];split;[split;auto|].
    exact (covered_head _ _ _ H HL).
Qed.

Lemma normal_unique n (m p q:memory n) : memory_reduces n m p -> memory_normal p=true ->
  memory_reduces n m q -> memory_normal q=true -> p=q.
Proof.
  intros HP HPN HQ HQN;destruct (memory_confluence _ _ _ _ HP HQ) as [v [HPV HQV]].
  pose proof (normal_reduces_equal _ _ _ HPN HPV).
  pose proof (normal_reduces_equal _ _ _ HQN HQV);congruence.
Qed.

Theorem covered_limit n (m p M:memory n) k : covers m p ->
  memory_reduces n m M -> memory_normal M=true ->
  memory_normal (memory_rounds k p)=true -> covers M (memory_rounds k p).
Proof.
  intros H HM HN HP;pose proof (rounds _ _ _ k H) as HC.
  assert (EM:M=memory_rounds k m).
  { apply (normal_unique _ m);[exact HM|exact HN|apply memory_rounds_reduces|].
    exact (covered_normal _ _ _ HC HP). }
  rewrite EM;exact HC.
Qed.
Corollary covered_results n (m p M P:memory n) k : covers m p ->
  memory_reduces n m M -> memory_normal M=true ->
  memory_reduces n p P -> memory_normal P=true ->
  memory_normal (memory_rounds k p)=true -> covers M P.
Proof.
  intros H HM HN HP HPN HK.
  assert (EP:P=memory_rounds k p) by
    (apply (normal_unique _ p);[exact HP|exact HPN|apply memory_rounds_reduces|exact HK]).
  rewrite EP;exact (covered_limit _ _ _ _ k H HM HN HK).
Qed.

Lemma normal_neutral_application n (f:memory n) : forall u,
  memory_normal f=true -> memory_normal u=true -> isLambda (erase f)=false ->
  memory_normal (memory_apply f u)=true.
Proof.
  induction f;intros u HF HU HL;cbn [memory_apply memory_normal memory_head_plain erase] in *;
    repeat rewrite andb_true_iff in *;try discriminate;intuition eauto.
Qed.
Theorem quiet_pass_normal n (m:memory n) : quiet m -> memory_normal (memory_pass m)=true.
Proof.
  induction m;intro HQ;cbn [quiet] in HQ;cbn [memory_pass memory_normal];try reflexivity.
  - apply andb_true_iff;split;[apply IHm1|apply IHm2];tauto.
  - apply andb_true_iff;split;[apply IHm1|apply IHm2];tauto.
  - destruct HQ as [HF [HU HL]];apply normal_neutral_application;[auto|auto|].
    destruct (quiet_descendant _ _ _ (pass_reduces _ m1) HF) as [_ [HE _]].
    rewrite <-HE;exact HL.
  - apply andb_true_iff;split;[apply IHm1|apply IHm2];tauto.
Qed.
Corollary quiet_pass_fields n (m:memory n) : quiet m -> fields (memory_pass m)=fields m.
Proof.
  intro H;destruct (quiet_descendant _ _ _ (pass_reduces _ m) H) as [_ [_ HF]];symmetry;exact HF.
Qed.

Corollary quiet_covered_fields n (m p:memory n) k : quiet m ->
  covers (memory_pass m) p -> memory_normal (memory_rounds k p)=true ->
  fields m<=memory_nodes (memory_rounds k p).
Proof.
  intros HQ HC HP.
  pose proof (covered_limit _ _ _ (memory_pass m) k HC
    (AbstractRewriting.rtc_refl _ _) (quiet_pass_normal _ _ HQ) HP) as H.
  rewrite <-(quiet_pass_fields _ _ HQ).
  eapply Nat.le_trans;[exact (field_bound _ _ _ H)|apply fields_nodes].
Qed.

End MemoryNormalCoverage.
Print Assumptions MemoryNormalCoverage.covered_normal.
Print Assumptions MemoryNormalCoverage.covered_limit.
Print Assumptions MemoryNormalCoverage.covered_results.
Print Assumptions MemoryNormalCoverage.quiet_pass_normal.
Print Assumptions MemoryNormalCoverage.quiet_covered_fields.
