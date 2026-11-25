(** Fuel-bounded construction of ORIGINAL equality witnesses. Success is
    sound without typing or profile premises. A supplied reduction profile
    proves termination, witness mass/rank and actual constructor/word work. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Reduction.
From PTSrk.NormalizationComplexity Require Import Bounds Rank.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass
  CertificateRankBounds CertificateEqualityOperations CertificateProfileEquality
  PositiveNormalizationReductionProfile NormalOrderEqualityStep.

Module NormalOrderEqualityTrace.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateRankBounds.CertificateRankBounds CertificateEqualityOperations.CertificateEqualityOperations
  CertificateProfileEquality.CertificateProfileEquality
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  NormalOrderEqualityStep.NormalOrderEqualityStep.

Fixpoint normalize {n} fuel (t : Term nat n) : option(Term nat n*EqualityCode n)*nat :=
  let r:=advance t in match fst r with
  |None=>(Some(t,Refl t),2+snd r)
  |Some(p,u)=>match fuel with
    |0=>(None,1+snd r)
    |S k=>let s:=normalize k u in match fst s with
      |None=>(None,2+snd r+snd s)
      |Some(v,e)=>(Some(v,Transitivity(Reduce p)e),4+snd r+snd s)
      end end end.

Theorem normalize_sound fuel : forall n (t v : Term nat n) e,
  fst(normalize fuel t)=Some(v,e) -> witnessed e t v /\ RkEval.normal_step v=None.
Proof.
  induction fuel as[|fuel IH];intros n t v e H;cbn [normalize] in H;
    destruct(advance t)as[[[p u]|]c]eqn:E;cbn [fst snd] in H.
  - discriminate.
  - injection H as EV EE;subst v e;split;[repeat split;reflexivity|].
    apply (proj1(advance_none _ t));rewrite E;reflexivity.
  - destruct(normalize fuel u)as[[[w f]|]d]eqn:F;cbn [fst snd] in H;[|discriminate].
    injection H as EV EE;subst v e.
    destruct(IH _ u w f ltac:(rewrite F;reflexivity))as[HF HN].
    destruct(advance_value _ t p u ltac:(rewrite E;reflexivity))as[ES[ET EN]].
    split;[eapply trans_witnessed with(u:=u);[repeat split;try reflexivity;assumption|exact HF]|exact HN].
  - injection H as EV EE;subst v e;split;[repeat split;reflexivity|].
    apply (proj1(advance_none _ t));rewrite E;reflexivity.
Qed.

Definition work_bound H M:=(H+1)*(4+charge M).

Theorem normalize_profile fuel : forall n (t : Term nat n) M R,
  Profile t fuel M -> maxRankLiteral t<=R ->
  exists v e, fst(normalize fuel t)=Some(v,e) /\ nodes v<=M /\
    equality_mass e<=(fuel+1)*(M+2) /\ equality_rank e<=R /\
    snd(normalize fuel t)<=work_bound fuel M.
Proof.
  induction fuel as[|fuel IH];intros n t M R HP HR;
    pose proof(profile_nodes _ _ _ _ HP)as HT;
    pose proof(advance_work _ t M HT)as HW;
    destruct(advance t)as[[[p u]|]c]eqn:E;cbn [snd] in HW.
  - destruct(advance_value _ t p u ltac:(rewrite E;reflexivity))as[ES[ET EN]].
    pose proof(profile_step_positive _ _ _ _ _ HP (RkEval.normal_step_sound _ _ EN));lia.
  - exists t,(Refl t);cbn [normalize];rewrite E;cbn [fst snd equality_mass equality_rank].
    unfold work_bound;repeat split;try reflexivity;lia.
  - destruct(advance_value _ t p u ltac:(rewrite E;reflexivity))as[ES[ET EN]].
    pose proof(RkEval.normal_step_sound _ _ EN)as HS.
    pose proof(step_rank_source _ p)as RP;rewrite ES in RP.
    pose proof(proj2(step_endpoint_ranks _ p))as RU;rewrite ET in RU.
    destruct(IH _ u M R (profile_step _ _ _ _ _ HP HS) ltac:(lia))
      as[v[e[EV[NV[ME[RE WE]]]]]].
    pose proof(step_mass_source _ p)as MP;rewrite ES in MP.
    exists v,(Transitivity(Reduce p)e);cbn [normalize];rewrite E;cbn [fst snd].
    destruct(normalize fuel u)as[[[w f]|]d]eqn:F;cbn [fst snd] in EV,WE|-*;[|discriminate].
    injection EV as EV EE;subst w f;cbn [equality_mass equality_rank].
    unfold work_bound in *;repeat split;try reflexivity;try assumption;nia.
  - exists t,(Refl t);cbn [normalize];rewrite E;cbn [fst snd equality_mass equality_rank].
    unfold work_bound;repeat split;try reflexivity;try assumption;nia.
Qed.

End NormalOrderEqualityTrace.
Print Assumptions NormalOrderEqualityTrace.normalize_sound.
Print Assumptions NormalOrderEqualityTrace.normalize_profile.
