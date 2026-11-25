(** Literal grades of both finite classifier-cache layers. The bounds use
    the original classifier's depth-independent grade theorem. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Rank Literals.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRankBounds
  CertificateClassifierErasure CertificateClassifierGrades CertificateSubstitution
  CertificateHereditaryCache CertificatePayloadCache CertificateStructureRanks.

Module CertificateCacheGrades.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificateRankBounds.CertificateRankBounds
  CertificateClassifierErasure.CertificateClassifierErasure CertificateClassifierGrades.CertificateClassifierGrades
  CertificateSubstitution.CertificateSubstitution CertificateHereditaryCache.CertificateHereditaryCache
  CertificatePayloadCache.CertificatePayloadCache.

Lemma subject_rank n (p : Certificate n) : maxRankLiteral (subject p)<=certificate_rank p.
Proof. destruct p; cbn [subject certificate_rank maximum List.fold_right maxRankLiteral]; lia. Qed.
Lemma type_rank n (p : Certificate n) : maxRankLiteral (type p)<=S (certificate_rank p).
Proof.
  pose proof (CertificateStructureRanks.type_rank _ p).
  pose proof (CertificateStructureRanks.allowance_bound _ p); lia.
Qed.
Lemma stamp_rank n (p : Certificate n) c R :
  certificate_rank p<=R -> maxRankLiteral (subject p)<=R -> maxRankLiteral (type p)<=R ->
  result_grade c<=R -> certificate_rank (stamp p c)<=R.
Proof.
  intros HP HS HT HC; unfold result_grade in HC;
    cbn [stamp certificate_rank maximum List.fold_right equality_rank]; lia.
Qed.

Theorem decorated_rank n (p : Certificate n) : forall G H R,
  context_rank G<=R -> certificate_rank p<=R -> (forall i,result_grade (H i)<=R) ->
  certificate_rank (decorate p G H)<=S R.
Proof.
  induction p as [n a|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e]; intros G H R HG HP HH.
  all: match goal with |- certificate_rank (decorate ?p _ _)<=_ =>
    pose proof (execute_grades _ p G H R HG HP HH) as HC;
    pose proof (subject_rank _ p) as HS; pose proof (type_rank _ p) as HT
  end.
  all: cbn [certificate_rank maximum List.fold_right] in HP,HS,HT.
  all: cbn [decorate]; apply stamp_rank; try exact HC.
  all: try solve [cbn [subject type maxRankLiteral]; lia].
  all: try solve [cbn [certificate_rank]; lia].
  all: try solve [cbn [execute result_grade certificate_rank maximum List.fold_right fst snd] in HC; exact HC].
  - pose proof (IHp G H R HG ltac:(lia) HH) as HPL.
    pose proof (IHq (G & A) (extend H a p) R ltac:(cbn [context_rank]; lia)
      ltac:(lia) (extend_grades n H a p R ltac:(lia) ltac:(lia) HH)) as HPR.
    cbn [certificate_rank maximum List.fold_right]; lia.
  - pose proof (IHp G H R HG ltac:(lia) HH) as HPL.
    pose proof (IHq (G & A) (extend H a p) R ltac:(cbn [context_rank]; lia)
      ltac:(lia) (extend_grades n H a p R ltac:(lia) ltac:(lia) HH)) as HPR.
    cbn [certificate_rank maximum List.fold_right]; lia.
  - pose proof (IHp G H R HG ltac:(lia) HH) as HPL.
    pose proof (IHq G H R HG ltac:(lia) HH) as HPR.
    cbn [certificate_rank maximum List.fold_right]; lia.
  - pose proof (literal_subst B u); cbn [type maxRankLiteral]; lia.
  - pose proof (IHp G H R HG ltac:(lia) HH) as HPL.
    cbn [certificate_rank maximum List.fold_right]; lia.
Qed.

Theorem payload_rank n (p : Certificate n) : forall G H R,
  context_rank G<=R -> certificate_rank p<=R -> (forall i,result_grade (H i)<=R) ->
  certificate_rank (decorate_payloads p G H)<=S R.
Proof.
  induction p as [n a|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e]; intros G H R HG HP HH;
    cbn [certificate_rank maximum List.fold_right] in HP;
    cbn [decorate_payloads certificate_rank maximum List.fold_right]; try lia.
  - pose proof (IHp G H R HG ltac:(lia) HH) as HL.
    pose proof (IHq (G & A) (extend H a p) R ltac:(cbn [context_rank]; lia)
      ltac:(lia) (extend_grades n H a p R ltac:(lia) ltac:(lia) HH)) as HR; lia.
  - pose proof (IHp G H R HG ltac:(lia) HH) as HL.
    pose proof (IHq (G & A) (extend H a p) R ltac:(cbn [context_rank]; lia)
      ltac:(lia) (extend_grades n H a p R ltac:(lia) ltac:(lia) HH)) as HR; lia.
  - pose proof (IHp G H R HG ltac:(lia) HH) as HL.
    pose proof (IHq G H R HG ltac:(lia) HH) as HR; lia.
  - pose proof (IHp G H R HG ltac:(lia) HH) as HL.
    pose proof (decorated_rank _ q G H R HG ltac:(lia) HH) as HR; lia.
Qed.

Theorem initialized_rank n (p : Certificate n) G H R :
  context_rank G<=R -> certificate_rank p<=R -> (forall i,result_grade (H i)<=R) ->
  certificate_rank (initialize p G H)<=R+2.
Proof.
  intros HG HP HH; unfold initialize.
  replace (R+2) with (S (S R)) by lia; apply payload_rank.
  - lia.
  - apply decorated_rank; assumption.
  - intro i; specialize (HH i); lia.
Qed.
End CertificateCacheGrades.
Print Assumptions CertificateCacheGrades.decorated_rank.
Print Assumptions CertificateCacheGrades.payload_rank.
Print Assumptions CertificateCacheGrades.initialized_rank.
