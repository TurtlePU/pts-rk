(** Sort literals are retained by non-erasing memory reduction. Sharing can
    only lower their maximum. Thus the raw coverage simulation preserves a
    literal bound independently of term growth or reduction length. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Rank SortBounds.
From PTSrk.SelfConsistency Require Import CertificateAdequacy NativeProofCodes
  PositiveNormalizationMemory PositiveNormalizationMemoryReduction
  MemoryPruning MemoryFieldCoverage MemoryMetadataNormalization MemoryCoreReduction
  NormalizedTypeJudgments NormalizedTypeReduction NormalizedLeanMemory
  NormalizedRawMemory NormalizedRawMemoryReduction.
Module MemoryLiteralBounds.
Import RankEstimate NativeProofCodes.NativeProofCodes
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  MemoryPruning.MemoryPruning MemoryFieldCoverage.MemoryFieldCoverage
  MemoryMetadataNormalization.MemoryMetadataNormalization MemoryCoreReduction.MemoryCoreReduction
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeReduction.NormalizedTypeReduction
  NormalizedLeanMemory.NormalizedLeanMemory NormalizedRawMemory.NormalizedRawMemory
  NormalizedRawMemoryReduction.NormalizedRawMemoryReduction.

Fixpoint literals {n} (m:memory n):nat:=match m with
| MSort r=>r |MVar _=>0
| MPi a b|MLam a b|MApp a b|Keep a b=>Nat.max (literals a) (literals b) end.
Lemma embedded n (t:Term nat n):literals (embed t)=maxRankLiteral t.
Proof. induction t;cbn [embed literals maxRankLiteral];congruence. Qed.
Lemma erased n (m:memory n):maxRankLiteral (erase m)<=literals m.
Proof. induction m;cbn [erase maxRankLiteral literals];lia. Qed.
Lemma renamed n (m:memory n):forall k rho,literals (@memory_rename n k rho m)=literals m.
Proof. induction m;intros;cbn [memory_rename literals];try rewrite IHm1,IHm2;reflexivity. Qed.
Lemma replacement_lower n (m:memory n):forall k mu,literals m<=literals (@memory_replace n k mu m).
Proof.
  induction m;intros;cbn [memory_replace literals];try lia;
    specialize (IHm1 _ mu);specialize (IHm2 _ (memory_transpose mu))||specialize (IHm2 _ mu);lia.
Qed.
Lemma lifted n k (mu:Fin n->memory k) R:(forall i,literals (mu i)<=R) ->
  forall i,literals (memory_transpose mu i)<=R.
Proof.
  intros H i;dependent elimination i;cbn [memory_transpose fin_match literals];[lia|].
  unfold memory_shift;rewrite renamed;apply H.
Qed.
Lemma replacement_upper n (m:memory n):forall k (mu:Fin n->memory k) R,
  literals m<=R ->(forall i,literals (mu i)<=R) ->literals (memory_replace mu m)<=R.
Proof.
  induction m;intros k mu R HM HI;cbn [memory_replace literals] in *;try lia;try apply HI.
  all: apply Nat.max_lub;[eapply IHm1|eapply IHm2];eauto using lifted;lia.
Qed.
Lemma substitution_upper n (b:memory (S n)) (u:memory n):
  literals (memory_subst b u)<=Nat.max (literals b) (literals u).
Proof.
  apply replacement_upper;[lia|];intro i;dependent elimination i;cbn [fin_match literals];lia.
Qed.
Theorem step_literals n k (m M:memory n):memory_step n k m M ->literals M=literals m.
Proof.
  intro H;induction H;cbn [literals];try congruence;try lia.
  pose proof (substitution_upper _ b u) as HU.
  pose proof (replacement_lower _ b _ (fin_match u (fun i=>MVar i))) as HL.
  change (literals b<=literals (memory_subst b u)) in HL;lia.
Qed.
Theorem reduction_literals n (m M:memory n):memory_reduces n m M ->literals M=literals m.
Proof. intro H;induction H;[reflexivity|];destruct H as [k H];rewrite IHRTC;eapply step_literals;exact H. Qed.
Theorem pruned_literals n (m M:memory n):pruning m M ->literals m<=literals M.
Proof. intro H;induction H;cbn [literals];lia. Qed.
Theorem covered_literals n (m M:memory n):covers m M ->literals m<=literals M.
Proof. intro H;induction H;cbn [literals];try lia;apply pruned_literals,H. Qed.
Lemma raw_literals n (G:Ctx nat n) t T (P:typ G t T):literals (raw P)=literals (lean P).
Proof. apply reduction_literals,MemoryMetadataNormalization.MemoryMetadataNormalization.reduces,raw_cleanup. Qed.
Theorem step_code_literals n (s:StepCode n) (G:Ctx nat n) T U
  (P:typ G (step_source s) T) (Q:typ G (step_target s) U):literals (lean Q)<=literals (lean P).
Proof.
  destruct (raw_reduction_cleanup _ _ _ _ P (address s)) as [M HM].
  pose proof (covered_literals _ _ _ (step_coverage _ s _ _ _ P Q _ HM)) as H.
  pose proof (reduction_literals _ _ _ (MemoryMetadataNormalization.MemoryMetadataNormalization.reduces _ _ _ HM)) as E.
  pose proof (reduction_literals _ _ _ (MemoryCoreReduction.MemoryCoreReduction.reduces _ (raw P) (address s))) as E'.
  rewrite raw_literals in H;rewrite E,E',raw_literals in H;exact H.
Qed.
Theorem step n t u:Reduction.step nat n t u ->forall (G:Ctx nat n) T U
  (P:typ G t T) (Q:typ G u U),literals (lean Q)<=literals (lean P).
Proof.
  intro HR;destruct (step_code_complete _ _ HR) as [s [<- <-]].
  intros;eapply step_code_literals.
Qed.
Theorem reduct n t u:reduces_to nat n t u ->forall (G:Ctx nat n) T U
  (P:typ G t T) (Q:typ G u U),literals (lean Q)<=literals (lean P).
Proof.
  intro HR;induction HR as [t|t u v H HR IH];intros G T U P Q.
  - rewrite (lean_unique _ _ _ _ _ Q P);reflexivity.
  - destruct (step_preserves _ _ _ H _ _ P) as [P'].
    eapply Nat.le_trans;[apply (IH _ _ _ P' Q)|eapply step;eassumption].
Qed.
End MemoryLiteralBounds.
Print Assumptions MemoryLiteralBounds.reduction_literals.
Print Assumptions MemoryLiteralBounds.covered_literals.
Print Assumptions MemoryLiteralBounds.reduct.
