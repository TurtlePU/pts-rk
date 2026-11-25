(** All conversion witnesses can be replaced simultaneously with bounded
    ORIGINAL equality codes. The whole typing tree and producer output stay
    fixed. The bound is independent of the input equality detours. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Typing Preservation Ranks DefEq.
From PTSrk.NormalizationComplexity Require Import Bounds Rank.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateRankBounds CertificateClassifierErasure CertificateClassifierGrades
  CertificateCacheCorrectness CertificateNativeSafety CertificateMass CertificateStructureMass
  CertificateStructurePackets CertificateEqualityOperations CertificateEndpointProfiles
  CertificateProfileEquality CertificateRewitnessing PositiveNormalizationSourceCoverage.

Module CertificateBoundedRewitnessing.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificateRankBounds.CertificateRankBounds
  CertificateClassifierErasure.CertificateClassifierErasure CertificateClassifierGrades.CertificateClassifierGrades
  CertificateCacheCorrectness.CertificateCacheCorrectness CertificateNativeSafety.CertificateNativeSafety
  CertificateStructureMass.CertificateStructureMass CertificateStructurePackets.CertificateStructurePackets
  CertificateEqualityOperations.CertificateEqualityOperations CertificateEndpointProfiles.CertificateEndpointProfiles
  CertificateProfileEquality.CertificateProfileEquality CertificateRewitnessing.CertificateRewitnessing.

Definition witness_cap R M := equality_cap (endpoint_cap R M) (endpoint_cap R M).
Definition full_cap R M := M*(witness_cap R M+1).

Theorem bounded_rewitnessing n (p : Certificate n) : forall G H R M,
  @wf nat RankSorts n G -> check G p=true -> valid_environment G H ->
  context_rank G<=R -> certificate_rank p<=R -> (forall i,result_grade (H i)<=R) ->
  structure_mass p<=M ->
  exists q, same_typing n p q /\ certificate_rank q<=R /\ equality_bound q (witness_cap R M).
Proof.
  induction p as [n a|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e]; intros G H R M WG HP HH HG HR HE HM.
  - exists (SortRule a); split; [constructor|split; [exact HR|exact I]].
  - exists (VariableRule i A); split; [constructor|split; [exact HR|exact I]].
  - cbn [check] in HP; repeat rewrite andb_true_iff in HP.
    destruct HP as [[[HP HQ] EP] EQ]; apply matchesb_correct in EP,EQ.
    cbn [certificate_rank maximum fold_right] in HR; cbn [structure_mass] in HM.
    pose proof (checked_typing _ _ _ _ _ (conj HP EP)) as PA.
    assert (WL : @wf nat RankSorts (S n) (G & A)) by (eapply wf_cons; eassumption).
    pose proof (extended_valid _ _ _ _ _ _ HH (conj HP EP)) as HL.
    destruct (IHp G H R M WG HP HH HG ltac:(lia) HE ltac:(lia)) as [p' [SP [RP BP]]].
    destruct (IHq (G & A) (extend H a p) R M WL HQ HL ltac:(cbn [context_rank];lia)
      ltac:(lia) (extend_grades n H a p R ltac:(lia) ltac:(lia) HE) ltac:(lia)) as [q' [SQ [RQ BQ]]].
    exists (ProductRule A B a b p' q'); split; [constructor; assumption|split].
    + cbn [certificate_rank maximum fold_right]; lia.
    + exact (conj BP BQ).
  - cbn [check] in HP; repeat rewrite andb_true_iff in HP.
    destruct HP as [[[HP HQ] EP] EQ]; apply matchesb_correct in EP,EQ.
    cbn [certificate_rank maximum fold_right] in HR; cbn [structure_mass] in HM.
    pose proof (checked_typing _ _ _ _ _ (conj HP EP)) as PA.
    assert (WL : @wf nat RankSorts (S n) (G & A)) by (eapply wf_cons; eassumption).
    pose proof (extended_valid _ _ _ _ _ _ HH (conj HP EP)) as HL.
    destruct (IHp G H R M WG HP HH HG ltac:(lia) HE ltac:(lia)) as [p' [SP [RP BP]]].
    destruct (IHq (G & A) (extend H a p) R M WL HQ HL ltac:(cbn [context_rank];lia)
      ltac:(lia) (extend_grades n H a p R ltac:(lia) ltac:(lia) HE) ltac:(lia)) as [q' [SQ [RQ BQ]]].
    exists (AbstractionRule A t B a p' q'); split; [constructor; assumption|split].
    + cbn [certificate_rank maximum fold_right]; lia.
    + exact (conj BP BQ).
  - cbn [check] in HP; repeat rewrite andb_true_iff in HP.
    destruct HP as [[[HP HQ] EP] EQ].
    cbn [certificate_rank maximum fold_right] in HR; cbn [structure_mass] in HM.
    destruct (IHp G H R M WG HP HH HG ltac:(lia) HE ltac:(lia)) as [p' [SP [RP BP]]].
    destruct (IHq G H R M WG HQ HH HG ltac:(lia) HE ltac:(lia)) as [q' [SQ [RQ BQ]]].
    exists (ApplicationRule t u A B p' q'); split; [constructor; assumption|split].
    + cbn [certificate_rank maximum fold_right]; lia.
    + exact (conj BP BQ).
  - cbn [check] in HP; repeat rewrite andb_true_iff in HP.
    destruct HP as [[[[[[HP HQ] EP] EQ] HC] ES] ET].
    apply matchesb_correct in EP,EQ; apply term_eqb_correct in ES,ET.
    cbn [certificate_rank maximum fold_right] in HR; cbn [structure_mass] in HM.
    destruct (IHp G H R M WG HP HH HG ltac:(lia) HE ltac:(lia)) as [p' [SP [RP BP]]].
    destruct (IHq G H R M WG HQ HH HG ltac:(lia) HE ltac:(lia)) as [q' [SQ [RQ BQ]]].
    destruct (endpoint_profiles _ p G H R M WG HP HH HG ltac:(lia) HE ltac:(lia)) as [_ PA].
    destruct (endpoint_profiles _ q G H R M WG HQ HH HG ltac:(lia) HE ltac:(lia)) as [PB _].
    rewrite (proj2 EP) in PA; rewrite (proj1 EQ) in PB.
    pose proof (equality_code_sound e HC) as EC; rewrite ES,ET in EC.
    destruct (common_reduct_witness _ A B (endpoint_cap R M) (endpoint_cap R M) R
      EC PA PB ltac:(lia) ltac:(lia)) as [f [HF [MF RF]]].
    exists (ConversionRule t A B a p' q' f); split; [constructor; assumption|split].
    + cbn [certificate_rank maximum fold_right]; lia.
    + exact (conj BP (conj BQ MF)).
Qed.

Corollary bounded_original_certificate n (p : Certificate n) G H R M :
  @wf nat RankSorts n G -> check G p=true -> valid_environment G H ->
  context_rank G<=R -> certificate_rank p<=R -> (forall i,result_grade (H i)<=R) ->
  structure_mass p<=M ->
  exists q, same_typing n p q /\ check G q=true /\
    CertificateMass.CertificateMass.certificate_mass q<=full_cap R M /\ certificate_rank q<=R /\
    PositiveNormalizationSourceCoverage.produce G q=PositiveNormalizationSourceCoverage.produce G p.
Proof.
  intros WG HP HH HG HR HE HM.
  destruct (bounded_rewitnessing _ p G H R M WG HP HH HG HR HE HM) as [q [HQ [RQ BQ]]].
  exists q; split; [exact HQ|split; [eapply checker; eassumption|split]].
  - pose proof (total_mass _ q _ BQ) as HB; rewrite (structure _ _ _ HQ) in HB.
    unfold full_cap; eapply Nat.le_trans; [exact HB|apply Nat.mul_le_mono_r; exact HM].
  - split; [exact RQ|apply producer; exact HQ].
Qed.
End CertificateBoundedRewitnessing.
Print Assumptions CertificateBoundedRewitnessing.bounded_rewitnessing.
Print Assumptions CertificateBoundedRewitnessing.bounded_original_certificate.
