(** Native rank-bounded counterparts of checked typing skeletons. Confluence
    supplies equality witnesses whose literal ranks come only from endpoints;
    this existence proof has no normalization/profile premise and no work claim.
    The executable recoder can then replace them without ever computing them. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Rank.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRankBounds
  CertificateEqualityOperations CertificateParallelSpans CertificateSpanRanks
  CertificateRewitnessing CertificateTypingSkeleton.

Module CertificateSkeletonRankWitness.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificateRankBounds.CertificateRankBounds
  CertificateEqualityOperations.CertificateEqualityOperations CertificateParallelSpans.CertificateParallelSpans
  CertificateRewitnessing.CertificateRewitnessing CertificateTypingSkeleton.CertificateTypingSkeleton.

Theorem rank_witness n (p : Certificate n) : forall G R,
  check G p=true -> certificate_rank (strip p)<=R ->
  exists q,same_typing n p q /\ certificate_rank q<=R.
Proof.
  induction p as [n a|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|n t A B a p IHp q IHq e];
    intros G R HP HR.
  1: solve [exists (SortRule a); split; [constructor|exact HR]].
  1: solve [exists (VariableRule i A); split; [constructor|exact HR]].
  all: cbn [check] in HP; repeat rewrite andb_true_iff in HP.
  all: cbn [strip certificate_rank equality_rank maximum List.fold_right] in HR;
    repeat rewrite Nat.max_lub_iff in HR.
  - destruct HP as [[[HP HQ] MP] MQ].
    destruct (IHp G R HP ltac:(tauto)) as [p' [SP RP]],
      (IHq (G & A) R HQ ltac:(tauto)) as [q' [SQ RQ]].
    exists (ProductRule A B a b p' q'); split; [constructor; assumption|].
    cbn [certificate_rank maximum List.fold_right]; repeat apply Nat.max_lub; tauto || lia.
  - destruct HP as [[[HP HQ] MP] MQ].
    destruct (IHp G R HP ltac:(tauto)) as [p' [SP RP]],
      (IHq (G & A) R HQ ltac:(tauto)) as [q' [SQ RQ]].
    exists (AbstractionRule A t B a p' q'); split; [constructor; assumption|].
    cbn [certificate_rank maximum List.fold_right]; repeat apply Nat.max_lub; tauto || lia.
  - destruct HP as [[[HP HQ] MP] MQ].
    destruct (IHp G R HP ltac:(tauto)) as [p' [SP RP]],
      (IHq G R HQ ltac:(tauto)) as [q' [SQ RQ]].
    exists (ApplicationRule t u A B p' q'); split; [constructor; assumption|].
    cbn [certificate_rank maximum List.fold_right]; repeat apply Nat.max_lub; tauto || lia.
  - destruct HP as [[[[[[HP HQ] MP] MQ] HC] ES] ET].
    destruct (IHp G R HP ltac:(tauto)) as [p' [SP RP]],
      (IHq G R HQ ltac:(tauto)) as [q' [SQ RQ]].
    apply term_eqb_correct in ES,ET.
    assert (HE : witnessed e A B) by (repeat split; assumption).
    destruct (CertificateSpanRanks.span_witness _ _ _ _ R (witnessed_span _ _ _ _ HE)
      ltac:(tauto) ltac:(tauto)) as [f [HF RF]].
    exists (ConversionRule t A B a p' q' f); split; [constructor; assumption|].
    cbn [certificate_rank maximum List.fold_right]; repeat apply Nat.max_lub; tauto || lia.
Qed.

Corollary checked_rank_witness n (p : Certificate n) G R :
  check G p=true -> certificate_rank (strip p)<=R ->
  exists q,strip q=strip p /\ check G q=true /\ certificate_rank q<=R.
Proof.
  intros HP HR; destruct (rank_witness _ _ _ _ HP HR) as [q [H RQ]].
  exists q; split; [symmetry; apply strip_same_typing; exact H|split].
  - eapply checker; eassumption.
  - exact RQ.
Qed.

End CertificateSkeletonRankWitness.
Print Assumptions CertificateSkeletonRankWitness.rank_witness.
Print Assumptions CertificateSkeletonRankWitness.checked_rank_witness.
