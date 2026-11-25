(** Actual equality witnesses for parallel spans retain endpoint literal
    ranks, independently of their length or the size of intermediate terms. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Rank.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRankBounds
  CertificateEqualityOperations CertificateConversionBounds CertificateParallelTraces
  CertificateParallelSpans CertificateParallelErasure.
Import ListNotations.

Module CertificateSpanRanks.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificateRankBounds.CertificateRankBounds
  CertificateEqualityOperations.CertificateEqualityOperations
  CertificateConversionBounds.CertificateConversionBounds
  CertificateParallelTraces.CertificateParallelTraces CertificateParallelSpans.CertificateParallelSpans
  CertificateParallelErasure.CertificateParallelErasure.

Theorem erased_rank n (s : instruction n) : forall R,
  maxRankLiteral (source s)<=R -> equality_rank (erase s)<=R.
Proof.
  induction s; intros R HR; cbn [source maxRankLiteral] in HR; cbn [erase].
  - exact HR.
  - apply product_equality_rank; [apply IHs1|apply IHs2]; lia.
  - apply lambda_equality_rank; [apply IHs1|apply IHs2]; lia.
  - apply application_equality_rank; [apply IHs1|apply IHs2]; lia.
  - cbn [equality_rank]; apply Nat.max_lub.
    + apply application_equality_rank.
      * apply lambda_equality_rank; [exact (ltac:(cbn [equality_rank]; lia))|apply IHs1; lia].
      * apply IHs2; lia.
    + pose proof (parallel_literal _ _ _ (instruction_sound _ s1)) as HB.
      pose proof (parallel_literal _ _ _ (instruction_sound _ s2)) as HU.
      cbn [step_rank maximum fold_right]; lia.
Qed.

Theorem trace_rank n (ps : list (instruction n)) : forall t u R,
  run ps t=Some u -> maxRankLiteral t<=R -> equality_rank (erase_trace t ps)<=R.
Proof.
  induction ps as [|p ps IH]; intros t u R HE HR; cbn [erase_trace equality_rank]; [exact HR|].
  cbn [run] in HE; destruct (term_eqb t (source p)) eqn:ET; [|discriminate].
  apply term_eqb_correct in ET; subst t.
  apply Nat.max_lub; [apply erased_rank; exact HR|].
  eapply IH; [exact HE|].
  pose proof (parallel_literal _ _ _ (instruction_sound _ p)); lia.
Qed.

Theorem path_witness n k (t u : Term nat n) R : path k t u -> maxRankLiteral t<=R ->
  exists e, witnessed e t u /\ equality_rank e<=R.
Proof.
  intros HP HR; destruct (path_trace _ _ _ _ HP) as [ps [HL [HE HW]]].
  exists (erase_trace t ps); split; [apply erase_trace_correct,HE|].
  eapply trace_rank; eassumption.
Qed.

Theorem span_witness n k (t u : Term nat n) R : span k t u ->
  maxRankLiteral t<=R -> maxRankLiteral u<=R ->
  exists e, witnessed e t u /\ equality_rank e<=R.
Proof.
  intros [v [HT HU]] RT RU.
  destruct (path_witness _ _ _ _ R HT RT) as [e [HE RE]],
    (path_witness _ _ _ _ R HU RU) as [f [HF RF]].
  exists (Transitivity e (Symmetry f)); split.
  - eapply trans_witnessed; [exact HE|apply symmetry_witnessed,HF].
  - cbn [equality_rank]; lia.
Qed.

End CertificateSpanRanks.
Print Assumptions CertificateSpanRanks.erased_rank.
Print Assumptions CertificateSpanRanks.trace_rank.
Print Assumptions CertificateSpanRanks.span_witness.
