(** Original equality codes bounded by the reduction profiles of their
    endpoints. Arbitrary conversion detours do not appear in the bound.
    These are native witness-existence results, not internal EA deductions. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Reduction DefEq Confluence.
From PTSrk.NormalizationComplexity Require Import Bounds Rank.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateMass CertificateRankBounds CertificateEqualityOperations CertificateParallelTraces
  PositiveNormalizationReductionProfile.

Module CertificateProfileEquality.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateRankBounds.CertificateRankBounds CertificateEqualityOperations.CertificateEqualityOperations
  CertificateParallelTraces.CertificateParallelTraces
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile.

Lemma step_mass_source n (p : StepCode n) : step_mass p<=nodes (step_source p).
Proof. induction p; cbn [step_mass step_source nodes]; lia. Qed.
Lemma step_rank_source n (p : StepCode n) : step_rank p<=maxRankLiteral (step_source p).
Proof. induction p; cbn [step_rank step_source maxRankLiteral maximum List.fold_right]; lia. Qed.

Theorem counted_witness n k (t u : Term nat n) : Steps k t u ->
  forall H M R, Profile t H M -> maxRankLiteral t<=R ->
  exists e, witnessed e t u /\ equality_mass e<=(k+1)*(M+2) /\ equality_rank e<=R.
Proof.
  intro HS; induction HS as [t|k t v u HV HS IH]; intros H M R HP HR.
  - exists (Refl t); split; [repeat split; reflexivity|split; [|exact HR]].
    pose proof (profile_nodes _ _ _ _ HP); cbn [equality_mass]; lia.
  - destruct (step_code_complete _ _ HV) as [p [EP EQ]].
    pose proof (profile_reduct _ 1 _ _ H M HP
      (steps_step 0 _ _ _ HV (steps_zero v))) as HPV.
    pose proof (parallel_literal _ _ _ (Confluence.step_par_step _ _ HV)) as RV.
    destruct (IH (H-1) M R HPV ltac:(lia)) as [e [HE [ME RE]]].
    exists (Transitivity (Reduce p) e); split.
    + eapply trans_witnessed with (u:=v); [repeat split; try reflexivity; assumption|exact HE].
    + pose proof (step_mass_source _ p) as MP; rewrite EP in MP.
      pose proof (step_rank_source _ p) as RP; rewrite EP in RP.
      pose proof (profile_nodes _ _ _ _ HP); cbn [equality_mass equality_rank]; split; nia.
Qed.

Definition equality_cap H M := 2+2*(H+1)*(M+2).

Theorem common_reduct_witness n (t u : Term nat n) H M R :
  def_equiv nat n t u -> Profile t H M -> Profile u H M ->
  maxRankLiteral t<=R -> maxRankLiteral u<=R ->
  exists e, witnessed e t u /\ equality_mass e<=equality_cap H M /\ equality_rank e<=R.
Proof.
  intros HC HT HU RT RU; apply def_equiv_prop in HC as [v [HTv HUv]].
  destruct (rtc_steps _ _ _ HTv) as [kt Hkt], (rtc_steps _ _ _ HUv) as [ku Hku].
  pose proof (proj1 (HT _ _ Hkt)) as Bkt; pose proof (proj1 (HU _ _ Hku)) as Bku.
  destruct (counted_witness _ _ _ _ Hkt H M R HT RT) as [e [HE [ME RE]]],
    (counted_witness _ _ _ _ Hku H M R HU RU) as [f [HF [MF RF]]].
  exists (Transitivity e (Symmetry f)); split.
  - eapply trans_witnessed; [exact HE|apply symmetry_witnessed,HF].
  - cbn [equality_mass equality_rank]; unfold equality_cap; split; nia.
Qed.

End CertificateProfileEquality.
Print Assumptions CertificateProfileEquality.counted_witness.
Print Assumptions CertificateProfileEquality.common_reduct_witness.
