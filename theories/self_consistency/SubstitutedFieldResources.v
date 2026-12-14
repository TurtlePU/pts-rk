(** Quantitative bounds for actual raw and hereditary field substitution.
    A fixed grade allowance gives a fixed tower-height overhead, even when
    the fields are already large. These local bounds do not assert that all
    internal auxiliary fields have bounded origins in the original source. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Typing Preservation Ranks.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds Runtime Morphisms Safety.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationReadback
  PositiveNormalizationSerialization PositiveNormalizationReductionProfile
  PositiveNormalizationMemory PositiveNormalizationMemoryTyping
  PositiveNormalizationMemoryBounds StandardReadback StandardWitnessBounds
  NormalFormAlgebra NormalTypeEnvironments NormalizedTypeJudgments
  NormalizedGradeSupport NormalizedHereditarySubstitution RawTypeSubstitution
  NormalizedNativeProfile NormalizedEnvironmentSafety ReadbackScriptBounds
  ElementaryTowerEnvelopes.
From PTSrk.SelfConsistency Require Import NormalizedEnvironmentAllowance
  NormalizedRedexAllowance NormalizedMemoryDescent.

Module SubstitutedFieldResources.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryTyping.PositiveNormalizationMemoryTyping
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  StandardReadback.StandardReadback StandardWitnessBounds.StandardWitnessBounds
  NormalFormAlgebra.NormalFormAlgebra NormalTypeEnvironments.NormalTypeEnvironments
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedGradeSupport.NormalizedGradeSupport
  NormalizedHereditarySubstitution.NormalizedHereditarySubstitution
  RawTypeSubstitution.RawTypeSubstitution
  NormalizedNativeProfile.NormalizedNativeProfile
  NormalizedEnvironmentSafety.NormalizedEnvironmentSafety
  ReadbackScriptBounds.ReadbackScriptBounds ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.

Theorem rank_safe_profile n (G : Ctx nat n) t T R :
  @Preservation.wf nat RankSorts n G -> @Typing.typ nat RankSorts n G t T ->
  RankSafe G t R -> Profile t (tower (S R) (2*nodes t+2)) (tower (S R) (2*nodes t+2)).
Proof.
  intros WG PT HS; apply original_normal_rounds_profile.
  eapply rank_safe_memory_normal; [exact WG|rewrite erase_embed; exact PT|].
  apply memory_safe_embed; exact HS.
Qed.

Definition field_cap R M := tower (S R) (2*M*M+2).

Lemma profile_field_bound k n (t : Term nat k) (sigma : Fin k -> Term nat n) R M :
  nodes t<=M -> 1<=M -> (forall i,nodes (sigma i)<=M) ->
  Profile (replace sigma t) (tower (S R) (2*nodes (replace sigma t)+2))
    (tower (S R) (2*nodes (replace sigma t)+2)) ->
  Profile (replace sigma t) (field_cap R M) (field_cap R M).
Proof.
  intros HT HM HI HP; pose proof (nodes_replace t n sigma M HM HI) as HS.
  assert (HB : tower (S R) (2*nodes (replace sigma t)+2)<=field_cap R M).
  { unfold field_cap; apply tower_monotone; nia. }
  eapply profile_mono; eassumption.
Qed.

Theorem normal_replacement_profile r k n (G : Ctx nat k) (D : Ctx nat n)
  sigma t T (P : typ G t T) R M :
  wf D -> Environment r G D sigma -> r<=R -> typ_supported R P ->
  nodes t<=M -> 1<=M -> (forall i,nodes (sigma i)<=M) ->
  Profile (replace sigma t) (field_cap R M) (field_cap R M).
Proof.
  intros WD E HR HP HT HM HI.
  destruct (NormalizedEnvironmentAllowance.NormalizedEnvironmentAllowance.normal_bound
    r R k n G D sigma t T P WD E HR
    (NormalizedRedexAllowance.NormalizedRedexAllowance.supported_allowance _ _ _ _ P _ HP))
    as [V [Q HQ]].
  apply profile_field_bound; try assumption.
  exact (NormalizedMemoryDescent.NormalizedMemoryDescent.independent_profile _ _ _ _ Q _ HQ).
Qed.

Theorem raw_replacement_profile r k n (G : Ctx nat k) (D : Ctx nat n)
  sigma tau ds t T (P : typ G t T) R M :
  wf D -> RawEnvironment r G D sigma tau ds -> r<=R -> typ_supported R P ->
  (forall i,RankSafe D (sigma i) R) ->
  nodes t<=M -> 1<=M -> (forall i,nodes (sigma i)<=M) ->
  Profile (replace sigma t) (field_cap R M) (field_cap R M).
Proof.
  intros WD E HR HP HSafe HT HM HI.
  pose (WG := NormalizedTypeStructure.NormalizedTypeStructure.context_of_typ P).
  destruct (proj1 original_typing _ _ WD) as [ND].
  apply profile_field_bound; try assumption.
  eapply rank_safe_profile; [exact ND| |].
  - eapply typing_replace; [exact (typed_original _ _ _ _ P)|].
    exact (raw_environment_native _ _ _ _ _ _ _ _ WG E).
  - exact (raw_replacement_safe _ _ _ _ _ _ _ _ _ _ P R WD E HR HP HSafe).
Qed.

Lemma readback_profile_bound n (t u : Term nat n) d H M :
  Profile t H M -> readN t d=Some u -> expansions d<=H /\ nodes u<=M.
Proof.
  intros HP ER; destruct (proj1 readback_standard _ _ _ _ ER) as [p EP].
  pose proof (HP _ _ (standard_walk _ _ _ p)) as Hbound.
  now rewrite EP in Hbound.
Qed.

Theorem hereditary_field r k n (G : Ctx nat k) (D : Ctx nat n)
  sigma t T (P : typ G t T) R M :
  wf D -> Environment r G D sigma -> r<=R -> typ_supported R P -> normalb t=true ->
  nodes t<=M -> 1<=M -> (forall i,nodes (sigma i)<=M) ->
  exists v V, replace_nf r t sigma=Some v /\ replace_nf r T sigma=Some V /\
    inhabited (typ D v V) /\ nodes v<=field_cap R M /\
    expansions (replacement_script r t sigma)<=field_cap R M.
Proof.
  intros WD E HR HP HN HT HM HI.
  destruct (hereditary r _ _ _ _ P HN _ _ _ WD E) as [v [V [Ev [EV [PV HH]]]]].
  pose proof (normal_replacement_profile _ _ _ _ _ _ _ _ P R M WD E HR HP HT HM HI) as Hprof.
  pose proof (replacement_readback _ _ _ _ _ _ HN (environment_normal _ _ _ _ E) Ev) as ER.
  destruct (readback_profile_bound _ _ _ _ _ _ Hprof ER) as [HE Hsize].
  exists v,V; split; [exact Ev|]; split; [exact EV|]; split; [exact PV|]; auto.
Qed.

Theorem raw_readback_field r k n (G : Ctx nat k) (D : Ctx nat n)
  sigma tau ds t T (P : typ G t T) R M d N V :
  wf D -> RawEnvironment r G D sigma tau ds -> r<=R -> typ_supported R P ->
  (forall i,RankSafe D (sigma i) R) ->
  nodes t<=M -> 1<=M -> (forall i,nodes (sigma i)<=M) ->
  readN t d=Some N -> replace_nf r N tau=Some V ->
  nodes V<=field_cap R M /\
  expansions (transported_script r d t sigma ds)<=field_cap R M.
Proof.
  intros WD E HR HP HSafe HT HM HI ER EV.
  pose proof (raw_replacement_profile _ _ _ _ _ _ _ _ _ _ P R M
    WD E HR HP HSafe HT HM HI) as Hprof.
  pose proof (transported_readback _ _ _ _ _ _ _ _ _ _ ER
    (raw_environment_reads _ _ _ _ _ _ E) EV) as Eout.
  destruct (readback_profile_bound _ _ _ _ _ _ Hprof Eout); auto.
Qed.

Definition script_cap R M := (8*M*M)^(3^field_cap R M).

Lemma trimmed_field n (t u : Term nat n) d R M :
  nodes t<=M*M -> 1<=M -> Profile t (field_cap R M) (field_cap R M) ->
  readN t d=Some u ->
  readN t (trim d)=Some u /\ code_size (encodeN (trim d))<=script_cap R M.
Proof.
  intros HT HM HP ER; split; [rewrite (proj1 (proj1 trim_readback _ _ _)); exact ER|].
  eapply Nat.le_trans; [exact (proj1 trimmed_size _ _ _ _ ER)|].
  unfold cap,script_cap.
  eapply Nat.le_trans with (m:=(8*M*M)^(3^expansions d)); [apply Nat.pow_le_mono_l; nia|].
  apply Nat.pow_le_mono_r; [nia|].
  apply Nat.pow_le_mono_r; [lia|exact (proj1 (readback_profile_bound _ _ _ _ _ _ HP ER))].
Qed.

Lemma field_cap_tower R M h seed : 2<=seed -> M<=tower h seed ->
  field_cap R M<=tower (h+R+10) (seed+3).
Proof.
  intros HS HM.
  pose proof (expression_bound
    (Sum (Product (Product (Constant 2) (Input 0)) (Input 0)) (Constant 2))
    h seed (fun _=>M) ltac:(intro; exact HM) ltac:(exact HS)) as HB.
  change (2*M*M+2<=tower (h+9) (seed+3)) in HB.
  unfold field_cap; eapply Nat.le_trans; [apply tower_monotone; exact HB|].
  rewrite <-tower_composition; replace (S R+(h+9)) with (h+R+10) by lia; reflexivity.
Qed.

Theorem field_scripts_tower R M h seed : 8<=seed -> M<=tower h seed ->
  field_cap R M<=tower (h+R+19) (seed+6) /\
  script_cap R M<=tower (h+R+19) (seed+6).
Proof.
  intros HS HM; pose proof (field_cap_tower R M h seed ltac:(lia) HM) as HF.
  assert (HM' : M<=tower (h+R+10) (seed+3)).
  { eapply Nat.le_trans; [exact HM|].
    eapply Nat.le_trans with (m:=tower h (seed+3));
      [apply tower_monotone; lia|apply tower_height_monotone; lia]. }
  pose proof (expression_bound
    (Power (Product (Product (Constant 8) (Input 0)) (Input 0))
      (Power (Constant 3) (Input 1)))
    (h+R+10) (seed+3) (fun i=>match i with 0=>M|_=>field_cap R M end)
    ltac:(intros [|i]; assumption) ltac:(change (8<=seed+3); lia)) as HC.
  change (script_cap R M<=tower (h+R+10+9) (seed+3+3)) in HC.
  split.
  - eapply Nat.le_trans; [exact HF|].
    eapply Nat.le_trans with (m:=tower (h+R+10) (seed+6));
      [apply tower_monotone; lia|apply tower_height_monotone; lia].
  - replace (h+R+10+9) with (h+R+19) in HC by lia.
    replace (seed+3+3) with (seed+6) in HC by lia; exact HC.
Qed.

End SubstitutedFieldResources.
Print Assumptions SubstitutedFieldResources.rank_safe_profile.
Print Assumptions SubstitutedFieldResources.profile_field_bound.
Print Assumptions SubstitutedFieldResources.normal_replacement_profile.
Print Assumptions SubstitutedFieldResources.raw_replacement_profile.
Print Assumptions SubstitutedFieldResources.readback_profile_bound.
Print Assumptions SubstitutedFieldResources.hereditary_field.
Print Assumptions SubstitutedFieldResources.raw_readback_field.
Print Assumptions SubstitutedFieldResources.trimmed_field.
Print Assumptions SubstitutedFieldResources.field_cap_tower.
Print Assumptions SubstitutedFieldResources.field_scripts_tower.
