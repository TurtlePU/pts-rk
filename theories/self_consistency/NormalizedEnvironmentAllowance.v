(** Derive image allowances from the actual auxiliary environment. Original
    type-rank uniqueness and original typed-substitution safety are unnecessary. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationScriptWorkers NormalFormAlgebra
  NormalizedTypeJudgments NormalizedTypeStructure NormalTypeEnvironments
  RawTypeSubstitution NormalizedOperationalRanks NormalizedRedexAllowance
  NormalizedAllowanceSubstitution NormalizedMemorySafety NormalizedMemoryFields
  NormalizedEnvironmentSafety.

Module NormalizedEnvironmentAllowance.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback NormalizationScriptWorkers.NormalizationScriptWorkers
  NormalFormAlgebra.NormalFormAlgebra NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeStructure.NormalizedTypeStructure NormalTypeEnvironments.NormalTypeEnvironments
  RawTypeSubstitution.RawTypeSubstitution NormalizedOperationalRanks.NormalizedOperationalRanks
  NormalizedRedexAllowance.NormalizedRedexAllowance NormalizedAllowanceSubstitution.NormalizedAllowanceSubstitution
  NormalizedMemorySafety.NormalizedMemorySafety NormalizedMemoryFields.NormalizedMemoryFields.

Lemma raw_image_rank r k n (G : Ctx nat k) (D : Ctx nat n) sigma tau ds i q :
  wf G -> wf D -> RawEnvironment r G D sigma tau ds ->
  Classified r G (G !! i) -> TypeRank D (sigma i) q -> q<=r.
Proof.
  intros WG WD EE [a [Ha [PA]]] HQ.
  assert (HV : TypeRank G (var i) a).
  { exists (G !! i);split;constructor;[exact (typ_variable G i WG)|exact PA]. }
  pose proof (rank_raw_replacement r _ _ _ _ _ _ _ _ _ WD EE HV) as HI.
  pose proof (rank_unique _ _ _ _ _ HI HQ);lia.
Qed.

Theorem raw_images r R k n (G : Ctx nat k) (D : Ctx nat n) sigma tau ds :
  wf G -> wf D -> RawEnvironment r G D sigma tau ds ->
  (forall i,TermBound D (sigma i) R) -> ImagesSafe r R D sigma.
Proof.
  intros WG WD EE HB i;split.
  - intros T P;exact (bound_any _ _ _ _ _ P (HB i)).
  - intros HL q HQ.
    assert (HN : isLambda (tau i)=true).
    { exact (NormalizedEnvironmentSafety.readback_lambda _ _ _ _
        (raw_environment_reads _ _ _ _ _ _ EE i) HL). }
    exact (raw_image_rank _ _ _ _ _ _ _ _ _ _ WG WD EE
      (environment_lambda _ _ _ _ (normalized_environment _ _ _ _ _ _ EE) i HN) HQ).
Qed.

Definition normal_raw_environment r k n (G : Ctx nat k) (D : Ctx nat n) sigma
  (E : Environment r G D sigma) : RawEnvironment r G D sigma sigma (quote_environment sigma).
Proof.
  constructor;[exact E|apply environment_quoted;exact (environment_normal _ _ _ _ E)|].
  exact (environment_typed _ _ _ _ E).
Defined.

Theorem normal_images r R k n (G : Ctx nat k) (D : Ctx nat n) sigma :
  wf G -> wf D -> Environment r G D sigma -> ImagesSafe r R D sigma.
Proof.
  intros WG WD E;eapply raw_images;[exact WG|exact WD|exact (normal_raw_environment _ _ _ _ _ _ E)|].
  intro i;destruct (environment_typed _ _ _ _ E i) as [T [ET [P]]].
  exists T,P;rewrite (normal_zero _ _ _ _ P (environment_normal _ _ _ _ E i));lia.
Qed.

Theorem raw_bound r R k n (G : Ctx nat k) (D : Ctx nat n) sigma tau ds t T (P : typ G t T) :
  wf D -> RawEnvironment r G D sigma tau ds -> r<=R -> allowance P<=R ->
  (forall i,TermBound D (sigma i) R) -> TermBound D (replace sigma t) R.
Proof.
  intros WD EE Hr HP HI.
  pose proof (raw_images _ _ _ _ _ _ _ _ _ (context_of_typ P) WD EE HI) as ES.
  destruct (raw_substitution _ _ _ _ P r _ _ _ _ _ WD EE) as [V [EV [Q]]].
  exists V,Q;pose proof (allowance_replacement _ _ _ _ P r _ _ _ _ _ R WD EE HP ES _ Q) as HQ.
  exact (Nat.le_trans _ _ _ HQ (Nat.max_lub _ _ _ (Nat.le_refl R) Hr)).
Qed.

Theorem normal_bound r R k n (G : Ctx nat k) (D : Ctx nat n) sigma t T (P : typ G t T) :
  wf D -> Environment r G D sigma -> r<=R -> allowance P<=R ->
  TermBound D (replace sigma t) R.
Proof.
  intros WD E Hr HP.
  eapply (raw_bound r R k n G D sigma sigma (quote_environment sigma) t T P);
    [exact WD|exact (normal_raw_environment _ _ _ _ _ _ E)|exact Hr|exact HP|].
  intro i;destruct (environment_typed _ _ _ _ E i) as [V [EV [Q]]].
  exists V,Q;rewrite (normal_zero _ _ _ _ Q (environment_normal _ _ _ _ E i));lia.
Qed.

End NormalizedEnvironmentAllowance.
Print Assumptions NormalizedEnvironmentAllowance.raw_image_rank.
Print Assumptions NormalizedEnvironmentAllowance.raw_images.
Print Assumptions NormalizedEnvironmentAllowance.normal_raw_environment.
Print Assumptions NormalizedEnvironmentAllowance.normal_images.
Print Assumptions NormalizedEnvironmentAllowance.raw_bound.
Print Assumptions NormalizedEnvironmentAllowance.normal_bound.
