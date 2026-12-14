(** Semantic redex allowances from original checked certificates and their
    explicit classifier environments. A fixed extra allowance over literal
    grades suffices; derivation depth, mass and conversion spans are separate. *)
From Stdlib Require Import Bool.Bool Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Typing Preservation Ranks.
From PTSrk.NormalizationComplexity Require Import Rank Greedy RedexRanks Safety.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateSubstitution CertificateRankBounds CertificateClassifierErasure CertificateClassifierBounds
  CertificateCacheCorrectness CertificateClassifierGrades.

Module CertificateNativeSafety.
Import NativeProofCodes.NativeProofCodes CertificateRankBounds.CertificateRankBounds
  CertificateSubstitution.CertificateSubstitution
  CertificateClassifierErasure.CertificateClassifierErasure
  CertificateClassifierBounds.CertificateClassifierBounds
  CertificateCacheCorrectness.CertificateCacheCorrectness
  CertificateClassifierGrades.CertificateClassifierGrades.

Lemma checked_typing n G (p : Certificate n) t T :
  checked G p t T -> @typ nat RankSorts n G t T.
Proof. intros [HP EP]; exact (retarget _ _ _ _ (certificate_sound _ _ HP) EP). Qed.

Theorem certificate_type_rank n (p : Certificate n) G H :
  check G p=true -> valid_environment G H ->
  TypeRank G (subject p) (fst (execute p G H)).
Proof.
  intros HP HH; exists (type p); split; [exact (certificate_sound _ _ HP)|].
  apply (checked_typing _ _ _ _ _ (execution_classifier _ _ _ _ HP HH)).
Qed.

Theorem certificate_safe n (p : Certificate n) : forall G H R,
  @wf nat RankSorts n G -> check G p=true -> valid_environment G H ->
  context_rank G<=R -> certificate_rank p<=R -> (forall i,result_grade (H i)<=R) ->
  RankSafe G (subject p) (S R).
Proof.
  induction p as [n a|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e]; intros G H R WG HP HH HG HR HE;
    cbn [subject RankSafe]; try exact I.
  all: cbn [check] in HP; repeat rewrite andb_true_iff in HP.
  all: cbn [certificate_rank maximum fold_right] in HR;
    repeat rewrite Nat.max_lub_iff in HR.
  - destruct HP as [[[HP HQ] EP] EQ]; apply matchesb_correct in EP,EQ.
    pose proof (checked_typing _ _ _ _ _ (conj HP EP)) as PA.
    assert (WL : @wf nat RankSorts (S n) (G & A)) by (eapply wf_cons; eassumption).
    pose proof (extended_valid _ _ _ _ _ _ HH (conj HP EP)) as HL.
    pose proof (extend_grades n H a p R ltac:(tauto) ltac:(tauto) HE) as EL.
    split.
    + pose proof (IHp G H R WG HP HH HG ltac:(tauto) HE) as HS.
      rewrite (proj1 EP) in HS; eapply safe_monotone; [exact HS|cbn [height];lia].
    + pose proof (IHq (G & A) (extend H a p) R WL HQ HL
        ltac:(cbn [context_rank];apply Nat.max_lub;tauto) ltac:(tauto) EL) as HS.
      rewrite (proj1 EQ) in HS; eapply safe_monotone; [exact HS|cbn [height];lia].
  - destruct HP as [[[HP HQ] EP] EQ]; apply matchesb_correct in EP,EQ.
    pose proof (checked_typing _ _ _ _ _ (conj HP EP)) as PA.
    assert (WL : @wf nat RankSorts (S n) (G & A)) by (eapply wf_cons; eassumption).
    pose proof (extended_valid _ _ _ _ _ _ HH (conj HP EP)) as HL.
    pose proof (extend_grades n H a p R ltac:(tauto) ltac:(tauto) HE) as EL.
    split.
    + pose proof (IHp G H R WG HP HH HG ltac:(tauto) HE) as HS.
      rewrite (proj1 EP) in HS; eapply safe_monotone; [exact HS|cbn [height];lia].
    + pose proof (IHq (G & A) (extend H a p) R WL HQ HL
        ltac:(cbn [context_rank];apply Nat.max_lub;tauto) ltac:(tauto) EL) as HS.
      rewrite (proj1 EQ) in HS; eapply safe_monotone; [exact HS|cbn [height];lia].
  - destruct HP as [[[HP HQ] EP] EQ]; apply matchesb_correct in EP,EQ.
    pose proof (IHp G H R WG HP HH HG ltac:(tauto) HE) as HF.
    pose proof (IHq G H R WG HQ HH HG ltac:(tauto) HE) as HU.
    rewrite (proj1 EP) in HF; rewrite (proj1 EQ) in HU.
    split; [eapply safe_monotone; [exact HF|cbn [height];lia]|].
    split; [eapply safe_monotone; [exact HU|cbn [height];lia]|].
    intros _ r Hrank.
    pose proof (certificate_type_rank _ p G H HP HH) as HT.
    rewrite (proj1 EP) in HT.
    pose proof (type_rank_unique G t r _ WG Hrank HT) as E.
    pose proof (execute_grades n p G H R HG ltac:(tauto) HE) as HB.
    unfold result_grade in HB; cbn [height]; lia.
  - destruct HP as [[[[[[HP HQ] EP] EQ] HC] ES] ET].
    apply matchesb_correct in EP.
    pose proof (IHp G H R WG HP HH HG ltac:(tauto) HE) as HS.
    rewrite (proj1 EP) in HS; eapply safe_monotone; [exact HS|cbn [height];lia].
Qed.

Theorem certificate_type_safe n (p : Certificate n) G H R :
  @wf nat RankSorts n G -> check G p=true -> valid_environment G H ->
  context_rank G<=R -> certificate_rank p<=R -> (forall i,result_grade (H i)<=R) ->
  RankSafe G (type p) (S (S R)).
Proof.
  intros WG HP HH HG HR HE.
  pose proof (execution_classifier _ p G H HP HH) as [HC [ES ET]].
  pose proof (execute_grades _ p G H R HG HR HE) as HB.
  unfold result_grade in HB.
  pose proof (certificate_safe _ (snd (execute p G H)) G H (S R)
    WG HC HH ltac:(lia) ltac:(lia) ltac:(intro i;specialize (HE i);lia)) as HS.
  rewrite ES in HS; exact HS.
Qed.

End CertificateNativeSafety.
Print Assumptions CertificateNativeSafety.checked_typing.
Print Assumptions CertificateNativeSafety.certificate_type_rank.
Print Assumptions CertificateNativeSafety.certificate_safe.
Print Assumptions CertificateNativeSafety.certificate_type_safe.
