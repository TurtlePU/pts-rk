(** The executable recoder's profile requirements follow from the ORIGINAL
    checker and native well-formed environment. This supplies actual output
    and work bounds, not an object-language EA proof of the profiles. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Typing Preservation Ranks.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateRankBounds CertificateClassifierErasure CertificateClassifierGrades
  CertificateCacheCorrectness CertificateNativeSafety CertificateMass CertificateStructureMass
  CertificateEndpointProfiles CertificateProfileEquality CertificateRewitnessing
  CertificateBoundedRewitnessing CertificateEqualityExecution PositiveNormalizationSourceCoverage.

Module CertificateEqualityProfiles.
Import NativeProofCodes.NativeProofCodes CertificateRankBounds.CertificateRankBounds
  CertificateClassifierErasure.CertificateClassifierErasure CertificateClassifierGrades.CertificateClassifierGrades
  CertificateCacheCorrectness.CertificateCacheCorrectness CertificateNativeSafety.CertificateNativeSafety CertificateMass.CertificateMass
  CertificateStructureMass.CertificateStructureMass CertificateEndpointProfiles.CertificateEndpointProfiles
  CertificateProfileEquality.CertificateProfileEquality CertificateRewitnessing.CertificateRewitnessing
  CertificateBoundedRewitnessing.CertificateBoundedRewitnessing CertificateEqualityExecution.CertificateEqualityExecution.

Theorem checked_requirements n (p:Certificate n) : forall G H R M,
  @wf nat RankSorts n G -> check G p=true -> valid_environment G H ->
  context_rank G<=R -> certificate_rank p<=R -> (forall i,result_grade(H i)<=R) ->
  structure_mass p<=M -> requirements p (endpoint_cap R M) (endpoint_cap R M) R.
Proof.
  induction p as[n a|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|n t A B a p IHp q IHq e];
    intros G H R M WG HP HH HG HR HE HM;cbn [requirements];try exact I.
  - cbn [check] in HP;repeat rewrite andb_true_iff in HP.
    destruct HP as[[[HP HQ]EP]EQ];apply matchesb_correct in EP,EQ.
    cbn [certificate_rank maximum fold_right] in HR;cbn [structure_mass] in HM.
    pose proof(checked_typing _ _ _ _ _ (conj HP EP))as PA.
    assert(WL:@wf nat RankSorts (S n)(G&A))by(eapply wf_cons;eassumption).
    pose proof(extended_valid _ _ _ _ _ _ HH (conj HP EP))as HL.
    split.
    + exact(IHp G H R M WG HP HH HG ltac:(lia) HE ltac:(lia)).
    + exact(IHq (G&A)(extend H a p) R M WL HQ HL ltac:(cbn [context_rank];lia)
        ltac:(lia)(extend_grades n H a p R ltac:(lia)ltac:(lia)HE)ltac:(lia)).
  - cbn [check] in HP;repeat rewrite andb_true_iff in HP.
    destruct HP as[[[HP HQ]EP]EQ];apply matchesb_correct in EP,EQ.
    cbn [certificate_rank maximum fold_right] in HR;cbn [structure_mass] in HM.
    pose proof(checked_typing _ _ _ _ _ (conj HP EP))as PA.
    assert(WL:@wf nat RankSorts (S n)(G&A))by(eapply wf_cons;eassumption).
    pose proof(extended_valid _ _ _ _ _ _ HH (conj HP EP))as HL.
    split.
    + exact(IHp G H R M WG HP HH HG ltac:(lia) HE ltac:(lia)).
    + exact(IHq (G&A)(extend H a p) R M WL HQ HL ltac:(cbn [context_rank];lia)
        ltac:(lia)(extend_grades n H a p R ltac:(lia)ltac:(lia)HE)ltac:(lia)).
  - cbn [check] in HP;repeat rewrite andb_true_iff in HP.
    destruct HP as[[[HP HQ]EP]EQ].
    cbn [certificate_rank maximum fold_right] in HR;cbn [structure_mass] in HM.
    split;[exact(IHp G H R M WG HP HH HG ltac:(lia) HE ltac:(lia))|
      exact(IHq G H R M WG HQ HH HG ltac:(lia) HE ltac:(lia))].
  - cbn [check] in HP;repeat rewrite andb_true_iff in HP.
    destruct HP as[[[[[[HP HQ]EP]EQ]HC]ES]ET].
    apply matchesb_correct in EP,EQ;apply term_eqb_correct in ES,ET.
    cbn [certificate_rank maximum fold_right] in HR;cbn [structure_mass] in HM.
    split;[exact(IHp G H R M WG HP HH HG ltac:(lia) HE ltac:(lia))|].
    split;[exact(IHq G H R M WG HQ HH HG ltac:(lia) HE ltac:(lia))|].
    split;[rewrite <-ES,<-ET;apply equality_code_sound,HC|].
    destruct(endpoint_profiles _ p G H R M WG HP HH HG ltac:(lia) HE ltac:(lia))as[_ PA],
      (endpoint_profiles _ q G H R M WG HQ HH HG ltac:(lia) HE ltac:(lia))as[PB _].
    rewrite(proj2 EP)in PA;rewrite(proj1 EQ)in PB.
    split;[exact PA|split;[exact PB|split;lia]].
Qed.

Definition work_cap R M n:=work_bound (endpoint_cap R M) (endpoint_cap R M) R (n+M) M.

Theorem executed_original_certificate n (p:Certificate n) G H R M :
  @wf nat RankSorts n G -> check G p=true -> valid_environment G H ->
  context_rank G<=R -> certificate_rank p<=R -> (forall i,result_grade(H i)<=R) ->
  structure_mass p<=M ->
  exists q, fst(run (endpoint_cap R M) p)=Some q /\ same_typing n p q /\
    check G q=true /\ certificate_mass q<=full_cap R M /\ certificate_rank q<=R /\
    snd(run (endpoint_cap R M) p)<=work_cap R M n /\
    PositiveNormalizationSourceCoverage.produce G q=PositiveNormalizationSourceCoverage.produce G p.
Proof.
  intros WG HP HH HG HR HE HM.
  pose proof(checked_requirements _ p G H R M WG HP HH HG HR HE HM)as HQ.
  destruct(run_complete _ p (endpoint_cap R M)(endpoint_cap R M)R(n+M)HQ HR ltac:(lia))
    as[q[EQ[RQ[BQ WQ]]]].
  pose proof(run_sound _ p _ q EQ)as SQ.
  exists q;split;[exact EQ|split;[exact SQ|split;[eapply checker;eassumption|split]]].
  - pose proof(total_mass _ q _ BQ)as MQ;rewrite(structure _ _ _ SQ)in MQ.
    unfold full_cap,witness_cap;eapply Nat.le_trans;[exact MQ|apply Nat.mul_le_mono_r,HM].
  - split;[exact RQ|split].
    + eapply Nat.le_trans;[exact WQ|];unfold work_cap,work_bound;apply Nat.mul_le_mono_r,HM.
    + apply producer,SQ.
Qed.

End CertificateEqualityProfiles.
Print Assumptions CertificateEqualityProfiles.checked_requirements.
Print Assumptions CertificateEqualityProfiles.executed_original_certificate.
