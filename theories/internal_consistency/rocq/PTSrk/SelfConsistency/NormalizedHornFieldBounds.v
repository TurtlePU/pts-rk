(** Complete local code budgets from actual auxiliary fields, scopes and
    grade support. Readback scripts are trimmed before they enter a rule;
    neither their supplied size nor an expanded proof-size bound is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds Rank Literals SortBounds.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes ExplicitRuleCodes
  CertificateMassEncoding PositiveNormalizationSyntaxBounds
  PositiveNormalizationCertificates PositiveNormalizationSerialization PositiveNormalizationReadback
  PositiveNormalizationReductionProfile StandardWitnessBounds ReadbackScriptBounds
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypingMemory
  NormalizedFieldStructure NormalizedClassifierFields NormalizedScopeFields
  NormalizedGradeSupport NormalizedRedexAllowance NormalizedMemoryFields NormalizedMemoryDescent
  NormalTypeEnvironments NormalizedEnvironmentAllowance
  NormalizedHornRules NormalizedHornCoverage NormalizedHornUniverse
  NormalizedReadbackHornBounds NormalizedReadbackTableResources.
Module NormalizedHornFieldBounds.
Import RankEstimate ContextLookupCodes.ContextLookupCodes CertificateMassEncoding.CertificateMassEncoding
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  StandardWitnessBounds.StandardWitnessBounds ReadbackScriptBounds.ReadbackScriptBounds
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypingMemory.NormalizedTypingMemory NormalizedFieldStructure.NormalizedFieldStructure
  NormalizedClassifierFields.NormalizedClassifierFields NormalizedScopeFields.NormalizedScopeFields
  NormalizedGradeSupport.NormalizedGradeSupport NormalizedRedexAllowance.NormalizedRedexAllowance
  NormalizedMemoryFields.NormalizedMemoryFields
  NormalizedMemoryDescent.NormalizedMemoryDescent NormalTypeEnvironments.NormalTypeEnvironments
  NormalizedEnvironmentAllowance.NormalizedEnvironmentAllowance
  NormalizedHornRules.NormalizedHornRules NormalizedHornCoverage.NormalizedHornCoverage
  NormalizedHornUniverse.NormalizedHornUniverse NormalizedReadbackHornBounds.NormalizedReadbackHornBounds
  NormalizedReadbackTableResources.NormalizedReadbackTableResources.
Import ListNotations.

Definition term_cap R K F:=3*(R+K+F+1)*F.
Definition context_cap R K F:=1+K*(3+term_cap R K F).
Definition profile_cap R F:=tower (S R) (2*(F*F)+2).
Definition script_cap H:=(8*H)^(3^H).
Definition local_budget R K F H:=budget R (K+script_cap H) H+
  32*(R+K+term_cap R K F+context_cap R K F+script_cap H+10).
Definition allowed R K F H i:=code_size (encode_instance i)<=local_budget R K F H.

Lemma term_code n (t:Term nat n) R K F : n<=K -> maxRankLiteral t<=R -> nodes t<=F ->
  code_size (encode_term t)<=term_cap R K F.
Proof. unfold term_cap;apply term_size. Qed.

Lemma context_code n : forall (G:Ctx nat n) (W:wf G) R K F,
  n<=K -> ContextLiterals G R -> context_fields W<=F ->
  code_size (encode_ctx G)<=1+n*(3+term_cap R K F).
Proof.
  induction n as [|n IH];intros G W R K F Hn HG HF.
  - dependent elimination W;reflexivity.
  - dependent elimination W as [wf_extend G A a PA HA].
    destruct HG as [HG HLA];change (typing_fields PA<=F) in HF.
    pose proof (context_bound _ _ _ _ PA (context_of_typ PA)) as HW.
    pose proof (IH G (context_of_typ PA) R K F ltac:(lia) HG ltac:(lia)) as HC.
    pose proof (subject_fields _ _ _ _ PA) as HNA.
    pose proof (term_code _ A R K F ltac:(lia) HLA ltac:(lia)) as HT.
    cbn [encode_ctx extend_code code_size];nia.
Qed.
Corollary bounded_context_code n (G:Ctx nat n) (W:wf G) R K F :
  n<=K -> ContextLiterals G R -> context_fields W<=F ->
  code_size (encode_ctx G)<=context_cap R K F.
Proof.
  intros Hn HL HF;pose proof (context_code _ _ W R K F Hn HL HF).
  unfold context_cap;nia.
Qed.

Lemma subject_profile n (G:Ctx nat n) t T (P:typ G t T) R F :
  typ_supported R P -> nodes t<=F -> Profile t (profile_cap R F) (profile_cap R F).
Proof.
  intros HP HF;pose proof (nodes_positive t) as Hpos.
  eapply profile_mono;[| |exact (supported_profile _ _ _ _ P R HP)];
    unfold profile_cap;apply tower_monotone;nia.
Qed.

Lemma substituted_profile n (G:Ctx nat n) A B U a b
  (PA:typ G A (𝓤 a)) (PB:typ (G&A) B (𝓤 b)) (PU:typ G U A) R F :
  normalb A=true -> normalb B=true -> normalb U=true -> a<=R ->
  nodes B<=F -> nodes U<=F -> Profile (subst B U) (profile_cap R F) (profile_cap R F).
Proof.
  intros HA HB HU Ha HBF HUF.
  pose (E:=single_environment a _ _ _ _ _ PA HA PU HU (Nat.le_refl a)).
  assert (HAllowance:allowance PB<=R) by (rewrite (normal_zero _ _ _ _ PB HB);lia).
  destruct (normal_bound a R _ _ _ _ (@push nat 0 n U) _ _ PB
    (context_of_typ PU) E Ha HAllowance) as [V [Q HQ]].
  change (typ G (subst B U) V) in Q;change (allowance Q<=R) in HQ.
  pose proof (nodes_subst B U) as Hnodes.
  eapply profile_mono;[| |exact (independent_profile _ _ _ _ Q R HQ)];
    unfold profile_cap;apply tower_monotone;nia.
Qed.

Lemma readback_derivation n (t v:Term nat n) d R K F H :
  n<=K -> Profile t H H -> maxRankLiteral t<=R -> readN t d=Some v ->
  derivable (allowed R K F H) (ReadNormal t (trim d) v).
Proof.
  intros Hn HP HR ER.
  assert (ES:n+code_size (encodeN (trim d))<=K+script_cap H).
  { pose proof (pruned_script _ _ _ _ _ _ HP ER);unfold script_cap;lia. }
  pose proof (proj1 readback_bound (trim d) _ t v H H R (K+script_cap H)
    ltac:(rewrite (proj1 (proj1 trim_readback _ _ _));exact ER) HP HR ES) as HD.
  assert (HI:forall i,bounded R (K+script_cap H) H i -> allowed R K F H i).
  { intros i Hi;unfold bounded,allowed,local_budget in *;lia. }
  exact (proj1 (monotone _ _ HI) _ HD).
Qed.

End NormalizedHornFieldBounds.
Print Assumptions NormalizedHornFieldBounds.context_code.
Print Assumptions NormalizedHornFieldBounds.bounded_context_code.
Print Assumptions NormalizedHornFieldBounds.subject_profile.
Print Assumptions NormalizedHornFieldBounds.substituted_profile.
Print Assumptions NormalizedHornFieldBounds.readback_derivation.
