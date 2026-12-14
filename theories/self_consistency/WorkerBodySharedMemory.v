(** Matched application in a shared memory. Its operands must have one
    bounded application representative because substitution combines them.
    The two operand computations may have different lengths. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax AbstractRewriting.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence PositiveNormalizationMemoryBounds MemoryPruning MemoryFieldCoverage
  MemoryNormalResults MemoryCoreReduction MemoryMetadataNormalization NormalizedLeanBudgets.

Module WorkerBodySharedMemory.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence.PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  MemoryPruning.MemoryPruning MemoryFieldCoverage.MemoryFieldCoverage MemoryNormalResults.MemoryNormalResults
  MemoryCoreReduction.MemoryCoreReduction NormalizedLeanBudgets.NormalizedLeanBudgets.

Fixpoint head {n} (t:memory n) : memory n :=
  match t with Keep v _=>head v | _=>t end.

Inductive visible {n} : memory n->memory n->Prop :=
| same_sort a : visible (MSort a) (MSort a)
| same_variable i : visible (MVar i) (MVar i)
| same_product a b c d : covers a c -> covers b d -> visible (MPi a b) (MPi c d)
| same_lambda a b c d : covers a c -> covers b d -> visible (MLam a b) (MLam c d)
| same_application f u g v : covers f g -> covers u v -> visible (MApp f u) (MApp g v).

Lemma identical n (t:memory n) : visible (head t) (head t).
Proof.
  induction t; cbn [head]; try assumption; constructor; apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive.
Qed.

Lemma transitive n (t u v:memory n) : visible t u -> visible u v -> visible t v.
Proof. intros H L; dependent elimination H; dependent elimination L; constructor; eapply cover_trans; eassumption. Qed.

Lemma pruned_heads n (t u:memory n) : pruning t u -> visible (head t) (head u).
Proof.
  intro H; induction H; cbn [head]; try assumption; constructor; apply cover_pruned; assumption.
Qed.

Lemma covered_heads n (t u:memory n) : covers t u -> visible (head t) (head u).
Proof.
  intro H; induction H; cbn [head]; try assumption; try apply identical.
  - apply pruned_heads; exact H.
  - eapply transitive; eassumption.
  - constructor; assumption.
  - constructor; assumption.
  - constructor; assumption.
Qed.

Lemma bounded_head n (t:memory n) B : Bounded t B -> Bounded (head t) B.
Proof. induction t; cbn [head]; auto; intro HT; apply IHt1; exact (proj1 (bounded_keep _ _ _ _ HT)). Qed.

Lemma application_rep n (f u:memory n) B : shared (MApp f u) B ->
  exists F U, Bounded (MApp F U) B /\ covers f F /\ covers u U.
Proof.
  intros [v [BV CV]]; pose proof (covered_heads _ _ _ CV) as H; cbn [head] in H.
  pose proof (bounded_head _ _ B BV) as HB; remember (head v) as V in H,HB.
  dependent elimination H; eauto.
Qed.

Lemma lambda_rep n (a:memory n) b B : shared (MLam a b) B ->
  exists A body, Bounded (MLam A body) B /\ covers a A /\ covers b body.
Proof.
  intros [v [BV CV]]; pose proof (covered_heads _ _ _ CV) as H; cbn [head] in H.
  pose proof (bounded_head _ _ B BV) as HB; remember (head v) as V in H,HB.
  dependent elimination H; eauto.
Qed.

Lemma lambda_body n (a:memory n) b g B : shared (Keep (MLam a b) g) B -> shared b B.
Proof.
  intro H; assert (K : shared (MLam a b) B).
  { eapply covered_shared; [apply cover_pruned,prune_drop,MemoryPruning.MemoryPruning.reflexive|exact H]. }
  destruct (lambda_rep _ _ _ _ K) as (A & body & HA & _ & Hb).
  exists body; split; [exact (proj2 (bounded_lam _ _ _ _ HA))|exact Hb].
Qed.

Theorem operand_results n (f u F U:memory n) kf ku B :
  shared (MApp f u) B -> covers F (memory_rounds kf f) -> covers U (memory_rounds ku u) ->
  shared (MApp F U) B.
Proof.
  intros H HF HU; destruct (application_rep _ f u B H) as (g & v & HB & FG & UV).
  exists (MApp (memory_rounds kf g) (memory_rounds ku v)); split.
  - eapply bounded_reduct; [exact HB|apply reduces_app; apply memory_rounds_reduces].
  - apply cover_app; eapply cover_trans; [exact HF|apply rounds;exact FG|exact HU|apply rounds;exact UV].
Qed.

(** The complete substituted body and all of its metadata are covered before
    the recursive body call returns or a hereditary replacement is available. *)
Theorem matched n (f u A:memory n) b T U kf ku B :
  shared (MApp f u) B -> covers (Keep (MLam A b) T) (memory_rounds kf f) ->
  covers U (memory_rounds ku u) ->
  shared b B /\ shared U B /\ shared (memory_subst b U) B.
Proof.
  intros H HF HU; pose proof (operand_results _ _ _ _ _ _ _ _ H HF HU) as K.
  destruct (application_rep _ _ _ B K) as (g & v & Hg & CG & CV).
  destruct (bounded_app _ _ _ _ Hg) as [BG BV].
  split; [apply (lambda_body _ A b T B);exists g; auto|split; [exists v; auto|]].
  pose proof (at_shared _ _ B nil K) as HK.
  eapply covered_shared; [|exact HK]; apply cover_pruned.
  cbn [contract_at memory_apply]; repeat apply prune_drop; apply MemoryPruning.MemoryPruning.reflexive.
Qed.

(** Any earlier computation reaching a shared representative has one covered
    normal result. All of its partial reductions reach that same result. *)
Theorem shared_limit n (t u:memory n) B : memory_reduces n t u -> shared u B ->
  exists N,memory_reduces n t N /\ memory_normal N=true /\ shared N B /\
    forall p,memory_reduces n t p -> memory_reduces n p N.
Proof.
  intros HU [M [BM CM]].
  pose proof (MemoryMetadataNormalization.MemoryMetadataNormalization.bounded_normal_rounds n M B BM) as HN.
  destruct (covered_converges _ _ _ _ CM (memory_rounds_reduces n (S B) M) HN)
    as (N & UN & NN & CN).
  assert (TN : memory_reduces n t N) by (eapply rtc_trans; eassumption).
  exists N; split; [exact TN|split; [exact NN|split]].
  - exists (memory_rounds (S B) M); split; [eapply bounded_reduct; [exact BM|apply memory_rounds_reduces]|exact CN].
  - intros p path; eapply reaches_normal; eassumption.
Qed.

Theorem earlier_body_limit n (f u A:memory n) b T U b0 kf ku B :
  shared (MApp f u) B -> covers (Keep (MLam A b) T) (memory_rounds kf f) ->
  covers U (memory_rounds ku u) -> memory_reduces (S n) b0 b ->
  exists N,memory_reduces n (memory_subst b0 U) N /\ memory_normal N=true /\ shared N B /\
    forall p,memory_reduces n (memory_subst b0 U) p -> memory_reduces n p N.
Proof.
  intros H HF HU HB; eapply shared_limit.
  - apply reduction_replaced; exact HB.
  - exact (proj2 (proj2 (matched _ _ _ _ _ _ _ _ _ _ H HF HU))).
Qed.
End WorkerBodySharedMemory.
Print Assumptions WorkerBodySharedMemory.operand_results.
Print Assumptions WorkerBodySharedMemory.matched.
Print Assumptions WorkerBodySharedMemory.earlier_body_limit.
