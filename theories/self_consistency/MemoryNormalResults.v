(** Coverage of normal results does not depend on synchronizing intermediate
    duplicate payloads. Existence of a normal memory result suffices for this
    qualitative comparison; quantitative callers retain their rank-only bound. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Arith.Wf_nat Lia.
From PTSrk Require Import Syntax AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemorySubstitution PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence PositiveNormalizationMemoryBounds
  MemoryFieldCoverage MemoryNormalCoverage.
Module MemoryNormalResults.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemorySubstitution.PositiveNormalizationMemorySubstitution
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence.PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  MemoryFieldCoverage.MemoryFieldCoverage MemoryNormalCoverage.MemoryNormalCoverage.

Lemma apply_nogrowth n (f:memory n) : forall u,
  memory_nodes (memory_apply f u)<=memory_nodes (MApp f u) -> isLambda (erase f)=false.
Proof.
  induction f;intros u H;try reflexivity.
  - pose proof (beta_nodes_strict _ f1 f2 u);cbn [memory_apply] in H;lia.
  - apply (IHf1 u);cbn [memory_apply memory_nodes] in H;cbn [memory_nodes];lia.
Qed.
Theorem pass_nogrowth n (t:memory n) :
  memory_nodes (memory_pass t)<=memory_nodes t -> memory_normal (memory_pass t)=true.
Proof.
  induction t;intro H;try reflexivity.
  all:pose proof (reduces_nodes _ _ _ (pass_reduces _ t1)) as H1;
      pose proof (reduces_nodes _ _ _ (pass_reduces _ t2)) as H2.
  all:cbn [memory_pass memory_nodes] in H;cbn [memory_pass memory_normal].
  - apply andb_true_iff;split;[apply IHt1|apply IHt2];lia.
  - apply andb_true_iff;split;[apply IHt1|apply IHt2];lia.
  - pose proof (reduces_nodes _ _ _ (apply_reduces _ (memory_pass t1) (memory_pass t2))) as HA.
    cbn [memory_nodes] in HA.
    apply normal_neutral_application;[apply IHt1;lia|apply IHt2;lia|].
    apply (apply_nogrowth _ _ (memory_pass t2));cbn [memory_nodes];lia.
  - apply andb_true_iff;split;[apply IHt1|apply IHt2];lia.
Qed.

Lemma reaches_normal n (t N p:memory n) : memory_reduces n t N -> memory_normal N=true ->
  memory_reduces n t p -> memory_reduces n p N.
Proof.
  intros HN HNormal HP;destruct (memory_confluence _ _ _ _ HP HN) as [v [HPV HNV]].
  pose proof (normal_reduces_equal _ _ _ HNormal HNV);subst;exact HPV.
Qed.
Theorem normal_passes n (t N:memory n) : memory_reduces n t N -> memory_normal N=true ->
  exists k,memory_normal (memory_rounds k t)=true.
Proof.
  intros HR HN;remember (memory_nodes N-memory_nodes t) as d eqn:E.
  revert t E HR;induction d using lt_wf_ind;intros t E HR.
  destruct (Nat.le_gt_cases (memory_nodes (memory_pass t)) (memory_nodes t)) as [HL|HG].
  - exists 1;apply pass_nogrowth,HL.
  - pose proof (reaches_normal _ _ _ _ HR HN (pass_reduces _ t)) as HP.
    pose proof (reduces_nodes _ _ _ HP) as HB.
    assert (HD:memory_nodes N-memory_nodes (memory_pass t)<d) by lia.
    destruct (H _ HD (memory_pass t) eq_refl HP) as [k HK];exists (S k);exact HK.
Qed.

Theorem normal_results n (m p M P:memory n) : covers m p ->
  memory_reduces n m M -> memory_normal M=true ->
  memory_reduces n p P -> memory_normal P=true -> covers M P.
Proof.
  intros HC HM HMN HP HPN;destruct (normal_passes _ _ _ HP HPN) as [k HK].
  exact (covered_results _ _ _ _ _ k HC HM HMN HP HPN HK).
Qed.
Corollary covered_converges n (m p P:memory n) : covers m p ->
  memory_reduces n p P -> memory_normal P=true ->
  exists M,memory_reduces n m M /\ memory_normal M=true /\ covers M P.
Proof.
  intros HC HP HPN;destruct (normal_passes _ _ _ HP HPN) as [k HK].
  pose proof (covered_normal _ _ _ (rounds _ _ _ k HC) HK) as HMN.
  exists (memory_rounds k m);split;[apply memory_rounds_reduces|split;[exact HMN|]].
  exact (normal_results _ _ _ _ _ HC (memory_rounds_reduces _ _ _) HMN HP HPN).
Qed.

Theorem reduction_replaced k (t v:memory k) : memory_reduces k t v ->
  forall n (mu:Fin k->memory n),memory_reduces n (memory_replace mu t) (memory_replace mu v).
Proof.
  intro H;induction H;intros;[constructor|].
  eapply rtc_trans;[|apply IHRTC].
  apply parallel_reduces,parallel_replace;[destruct H as [j H];exact (step_parallel _ _ _ _ H)|].
  intro i;apply mp_refl.
Qed.

Theorem application_results n kf ku h (f u F U V:memory n) :
  covers F (memory_rounds kf f) -> covers U (memory_rounds ku u) ->
  memory_normal (memory_rounds h (MApp f u))=true ->
  memory_reduces n (MApp F U) V -> memory_normal V=true ->
  covers V (memory_rounds h (MApp f u)).
Proof.
  intros HF HU HN HV HVN;eapply normal_results;[apply cover_app;[exact HF|exact HU]|exact HV|exact HVN| |exact HN].
  eapply reaches_normal;[apply memory_rounds_reduces|exact HN|].
  apply reduces_app;apply memory_rounds_reduces.
Qed.
Corollary application_result n k (f u F U V:memory n) :
  covers F (memory_rounds k f) -> covers U (memory_rounds k u) ->
  memory_normal (memory_rounds k (MApp f u))=true ->
  memory_reduces n (MApp F U) V -> memory_normal V=true ->
  covers V (memory_rounds k (MApp f u)).
Proof. apply application_results. Qed.
Theorem beta_results n kf ku h (f u A:memory n) b T U B Q :
  covers (Keep (MLam A b) T) (memory_rounds kf f) -> covers U (memory_rounds ku u) ->
  memory_normal (memory_rounds h (MApp f u))=true ->
  memory_normal A=true -> memory_normal T=true -> memory_normal U=true ->
  memory_reduces n (memory_subst b U) B -> memory_normal B=true -> covers Q B ->
  covers Q (memory_rounds h (MApp f u)).
Proof.
  intros HF HU HN HA HT HUN HB HBN HQ.
  pose (V:=Keep (Keep (Keep (Keep B A) U) (MSort 0)) T).
  eapply cover_trans with (u:=V).
  - eapply cover_trans;[exact HQ|];apply cover_pruned;
      repeat apply MemoryPruning.MemoryPruning.prune_drop;apply MemoryPruning.MemoryPruning.reflexive.
  - apply (application_results _ _ _ _ _ _ _ _ V HF HU HN).
    + eapply rtc_trans;[apply apply_reduces|].
      cbn [memory_apply];unfold V;repeat apply reduces_keep;try constructor;exact HB.
    + unfold V;cbn [memory_normal];now rewrite HBN,HA,HUN,HT.
Qed.
Corollary beta_result n k (f u A:memory n) b T U B Q :
  covers (Keep (MLam A b) T) (memory_rounds k f) -> covers U (memory_rounds k u) ->
  memory_normal (memory_rounds k (MApp f u))=true ->
  memory_normal A=true -> memory_normal T=true -> memory_normal U=true ->
  memory_reduces n (memory_subst b U) B -> memory_normal B=true -> covers Q B ->
  covers Q (memory_rounds k (MApp f u)).
Proof. apply beta_results. Qed.

End MemoryNormalResults.
Print Assumptions MemoryNormalResults.pass_nogrowth.
Print Assumptions MemoryNormalResults.normal_passes.
Print Assumptions MemoryNormalResults.normal_results.
Print Assumptions MemoryNormalResults.covered_converges.
Print Assumptions MemoryNormalResults.reduction_replaced.
Print Assumptions MemoryNormalResults.application_result.
Print Assumptions MemoryNormalResults.beta_result.
Print Assumptions MemoryNormalResults.application_results.
Print Assumptions MemoryNormalResults.beta_results.
