(** Successful equality filling preserves literal ranks and both cache layers.
    These invariants use raw execution only: no typing, coherence, profile or
    termination premise is involved. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Rank.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRankBounds CertificateProfileEquality
  CertificatePayloadCache CertificateTypingSkeleton CertificateSkeletonReady
  StructuralEqualityCosts
  NormalOrderEqualityStep NormalOrderEqualityTrace NormalOrderEqualityComparison
  CertificateEqualityExecution.

Module CertificateEqualityInvariants.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificateRankBounds.CertificateRankBounds
  CertificateProfileEquality.CertificateProfileEquality
  CertificatePayloadCache.CertificatePayloadCache CertificateTypingSkeleton.CertificateTypingSkeleton
  CertificateSkeletonReady.CertificateSkeletonReady NormalOrderEqualityStep.NormalOrderEqualityStep
  NormalOrderEqualityTrace.NormalOrderEqualityTrace CertificateEqualityExecution.CertificateEqualityExecution.

Theorem normalize_rank fuel : forall n (t v : Term nat n) e,
  fst(normalize fuel t)=Some(v,e) -> equality_rank e<=maxRankLiteral t.
Proof.
  induction fuel as [|fuel IH];intros n t v e H;cbn [normalize] in H;
    destruct (advance t) as [[[p u]|] c] eqn:E;cbn [fst snd] in H.
  - discriminate.
  - injection H as <- <-;reflexivity.
  - destruct (normalize fuel u) as [[[w f]|] d] eqn:F;cbn [fst snd] in H;[|discriminate].
    injection H as <- <-.
    pose proof (IH _ u w f ltac:(rewrite F;reflexivity)) as RF.
    destruct (advance_value _ t p u ltac:(rewrite E;reflexivity)) as [ES [ET EN]].
    pose proof (step_rank_source _ p) as RP;rewrite ES in RP.
    pose proof (proj2 (step_endpoint_ranks _ p)) as RU;rewrite ET in RU.
    cbn [equality_rank];lia.
  - injection H as <- <-;reflexivity.
Qed.

Theorem compare_rank n fuel (t u : Term nat n) e :
  fst (NormalOrderEqualityComparison.compare fuel t u)=Some e ->
  equality_rank e<=Nat.max (maxRankLiteral t) (maxRankLiteral u).
Proof.
  unfold NormalOrderEqualityComparison.compare.
  destruct (normalize fuel t) as [[[v p]|] c] eqn:ET,
    (normalize fuel u) as [[[w q]|] d] eqn:EU;cbn [fst snd];try discriminate.
  destruct (fst (StructuralEqualityCosts.term_costed v w));[|discriminate].
  intro E;injection E as <-.
  pose proof (normalize_rank fuel _ t v p ltac:(rewrite ET;reflexivity)).
  pose proof (normalize_rank fuel _ u w q ltac:(rewrite EU;reflexivity)).
  cbn [equality_rank];lia.
Qed.

Theorem run_rank n (p : Certificate n) : forall fuel q,
  fst (run fuel p)=Some q -> certificate_rank q<=certificate_rank p.
Proof.
  induction p as [n a|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|n t A B a p IHp q IHq e];
    intros fuel v E;cbn [run] in E.
  - injection E as <-;reflexivity.
  - injection E as <-;reflexivity.
  - unfold join2 in E;destruct (run fuel p) as [[p'|] c] eqn:P,
      (run fuel q) as [[q'|] d] eqn:Q;cbn [fst] in E;try discriminate.
    injection E as <-.
    pose proof (IHp fuel p' ltac:(rewrite P;reflexivity));pose proof (IHq fuel q' ltac:(rewrite Q;reflexivity)).
    cbn [certificate_rank maximum fold_right];lia.
  - unfold join2 in E;destruct (run fuel p) as [[p'|] c] eqn:P,
      (run fuel q) as [[q'|] d] eqn:Q;cbn [fst] in E;try discriminate.
    injection E as <-.
    pose proof (IHp fuel p' ltac:(rewrite P;reflexivity));pose proof (IHq fuel q' ltac:(rewrite Q;reflexivity)).
    cbn [certificate_rank maximum fold_right];lia.
  - unfold join2 in E;destruct (run fuel p) as [[p'|] c] eqn:P,
      (run fuel q) as [[q'|] d] eqn:Q;cbn [fst] in E;try discriminate.
    injection E as <-.
    pose proof (IHp fuel p' ltac:(rewrite P;reflexivity));pose proof (IHq fuel q' ltac:(rewrite Q;reflexivity)).
    cbn [certificate_rank maximum fold_right];lia.
  - unfold join3 in E;destruct (run fuel p) as [[p'|] c] eqn:P,
      (run fuel q) as [[q'|] d] eqn:Q,
      (NormalOrderEqualityComparison.compare fuel A B) as [[f|] k] eqn:F;
      cbn [fst] in E;try discriminate.
    injection E as <-.
    pose proof (IHp fuel p' ltac:(rewrite P;reflexivity));pose proof (IHq fuel q' ltac:(rewrite Q;reflexivity)).
    pose proof (compare_rank _ fuel A B f ltac:(rewrite F;reflexivity)).
    cbn [certificate_rank maximum fold_right];lia.
Qed.

Theorem run_ready n (p : Certificate n) fuel q :
  ready p -> fst (run fuel p)=Some q -> ready q.
Proof.
  intros HP E;apply (proj1 (strip_ready _ q)).
  rewrite <-(strip_same_typing _ _ _ (run_sound _ p fuel q E)).
  apply strip_ready,HP.
Qed.

End CertificateEqualityInvariants.
Print Assumptions CertificateEqualityInvariants.normalize_rank.
Print Assumptions CertificateEqualityInvariants.compare_rank.
Print Assumptions CertificateEqualityInvariants.run_rank.
Print Assumptions CertificateEqualityInvariants.run_ready.
