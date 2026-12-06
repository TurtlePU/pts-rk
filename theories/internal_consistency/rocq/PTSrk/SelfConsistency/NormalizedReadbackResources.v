(** Grade-supported readbacks have a derived expansion budget. Composing it
    with the existing standard pullback construction bounds the complete
    witness list, without an assumed fuel or script-size premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationReadback PositiveNormalizationReductionProfile
  StandardReduction StandardReadback StandardWitnessBounds
  StandardReductionPrograms StandardPullbackTrace ReadbackComparisonWitnesses
  CertificateConversionBounds NormalizedTypeJudgments NormalizedGradeSupport
  NormalizedNativeProfile.

Module NormalizedReadbackResources.
Import PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  StandardReduction.StandardReduction StandardReadback.StandardReadback
  StandardWitnessBounds.StandardWitnessBounds
  StandardReductionPrograms.StandardReductionPrograms StandardPullbackTrace.StandardPullbackTrace
  CertificateConversionBounds.CertificateConversionBounds
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedGradeSupport.NormalizedGradeSupport
  NormalizedNativeProfile.NormalizedNativeProfile.

Theorem readback_profile n (G : Ctx nat n) t T (P : typ G t T) R d N :
  typ_supported R P -> readN t d=Some N ->
  expansions d<=tower (S R) (2*nodes t+2) /\
  nodes N<=tower (S R) (2*nodes t+2).
Proof.
  intros HP HR; destruct (proj1 readback_standard _ _ _ _ HR) as [p Ep].
  pose proof (supported_profile _ _ _ _ P R HP _ _ (standard_walk _ _ _ p)) as H.
  now rewrite Ep in H.
Qed.

Theorem supported_transport_trace n (G : Ctx nat n) t T (P : typ G t T) R k v d N seed :
  typ_supported R P -> path k t v -> readN t d=Some N ->
  encodingSize t<=seed -> 2*nodes t+2<=seed -> k<=seed -> 5<=seed ->
  exists j s p ps, NormalPath j v N /\ NormalPath j t s /\ execute p t=Some v /\
    check_trace t v ps=true /\ length ps=S j /\ j<=expansions d /\
    Forall (fun q=>steps q+1<=tower (S R+k+57) (seed+19)) ps /\
    code_size (encode_trace ps)<=tower (S R+k+57) (seed+19) /\
    code_size (encode p)<=tower (k+30) (seed+10).
Proof.
  intros HP Hpath HR HE HN HK Hseed.
  apply ReadbackComparisonWitnesses.transport_trace; try assumption.
  eapply Nat.le_trans; [exact (proj1 (readback_profile _ _ _ _ P R _ _ HP HR))|].
  apply tower_monotone; exact HN.
Qed.

End NormalizedReadbackResources.
Print Assumptions NormalizedReadbackResources.readback_profile.
Print Assumptions NormalizedReadbackResources.supported_transport_trace.
