(** Actual bounded conversion-witness construction. This normalizes the two
    supplied endpoints and compares their outputs. It does not execute the
    old confluence witness. Profiles remain explicit native premises. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax AbstractRewriting DefEq.
From PTSrk.NormalizationComplexity Require Import Bounds Rank.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateMass CertificateMassEncoding CertificateRankBounds CertificateEqualityOperations
  CertificateProfileEquality PositiveNormalizationReductionProfile StructuralEqualityCosts
  NormalOrderEqualityTrace NormalFormCoherence StandardReductionPullback.

Module NormalOrderEqualityComparison.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateMassEncoding.CertificateMassEncoding CertificateRankBounds.CertificateRankBounds
  CertificateEqualityOperations.CertificateEqualityOperations CertificateProfileEquality.CertificateProfileEquality
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  StructuralEqualityCosts.StructuralEqualityCosts NormalOrderEqualityTrace.NormalOrderEqualityTrace.

Definition compare {n} H (t u : Term nat n) : option(EqualityCode n)*nat :=
  let a:=normalize H t in let b:=normalize H u in
  match fst a,fst b with
  |Some(v,e),Some(w,f)=>let r:=term_costed v w in
      (if fst r then Some(Transitivity e(Symmetry f)) else None,5+snd a+snd b+snd r)
  |_,_=>(None,3+snd a+snd b) end.

Lemma witness_equiv n (e : EqualityCode n) t u : witnessed e t u -> def_equiv nat n t u.
Proof. intros[HC[ES ET]];rewrite <-ES,<-ET;apply equality_code_sound,HC. Qed.

Theorem compare_sound n H (t u : Term nat n) e : fst(compare H t u)=Some e -> witnessed e t u.
Proof.
  unfold compare;destruct(normalize H t)as[[[v p]|]c]eqn:ET,
    (normalize H u)as[[[w q]|]d]eqn:EU;cbn [fst snd];try discriminate.
  pose proof(term_costed_correct _ v _ w)as EC.
  destruct(term_costed v w)as[b k]eqn:EB;cbn [fst] in EC|-*;destruct b;[|discriminate].
  symmetry in EC;apply term_eqb_correct in EC;subst w;intro E;injection E as <-.
  destruct(normalize_sound H _ t v p ltac:(rewrite ET;reflexivity))as[HP NP],
    (normalize_sound H _ u v q ltac:(rewrite EU;reflexivity))as[HQ NQ].
  eapply trans_witnessed;[exact HP|apply symmetry_witnessed,HQ].
Qed.

Definition work_bound H M R n:=5+2*NormalOrderEqualityTrace.work_bound H M+(R+n+M+1)*M.

Theorem compare_profile n H M R (t u : Term nat n) :
  def_equiv nat n t u -> Profile t H M -> Profile u H M ->
  maxRankLiteral t<=R -> maxRankLiteral u<=R ->
  exists e, fst(compare H t u)=Some e /\ witnessed e t u /\
    equality_mass e<=equality_cap H M /\ equality_rank e<=R /\
    snd(compare H t u)<=work_bound H M R n.
Proof.
  intros HC HT HU RT RU.
  destruct(normalize_profile H _ t M R HT RT)as[v[e[ET[NV[ME[RE WE]]]]]],
    (normalize_profile H _ u M R HU RU)as[w[f[EU[NW[MF[RF WF]]]]]].
  destruct(normalize_sound H _ t v e ET)as[HE NE],
    (normalize_sound H _ u w f EU)as[HF NF].
  assert(EVW:v=w).
  { apply NormalFormCoherence.normal_conversion_identity.
    - apply StandardReductionPullback.none_normal,NE.
    - apply StandardReductionPullback.none_normal,NF.
    - transitivity t;[symmetry;apply(witness_equiv _ _ _ _ HE)|].
      transitivity u;[exact HC|apply(witness_equiv _ _ _ _ HF)]. }
  subst w.
  assert(EC:fst(term_costed v v)=true).
  { rewrite term_costed_correct;apply term_eqb_correct;reflexivity. }
  assert(RV:maxRankLiteral v<=R).
  { pose proof(proj2(equality_endpoint_ranks _ e))as ER;rewrite (proj2(proj2 HE)) in ER;lia. }
  pose proof(term_costed_bound _ v _ v)as EW.
  pose proof(encoding_nodes _ v R RV)as EN.
  exists(Transitivity e(Symmetry f));split.
  - unfold compare;rewrite ET,EU,EC;reflexivity.
  - split;[eapply trans_witnessed;[exact HE|apply symmetry_witnessed,HF]|].
    split;[cbn [equality_mass];unfold equality_cap;lia|].
    split;[cbn [equality_rank];lia|].
    unfold compare;rewrite ET,EU;cbn [snd];unfold work_bound;nia.
Qed.

End NormalOrderEqualityComparison.
Print Assumptions NormalOrderEqualityComparison.compare_sound.
Print Assumptions NormalOrderEqualityComparison.compare_profile.
