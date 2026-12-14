(** The auxiliary environments give normalized substituted types. Convert
    these to the ORIGINAL typed-substitution interface before applying its
    rank-safety theorem. No typing or safety of a substituted result is a
    premise. This is a native comparison, not an arithmetic deduction. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Typing Preservation Ranks DefEq AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy RedexRanks Morphisms Safety.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts NormalFormAlgebra
  NormalizedTypeJudgments NormalizedGradeSupport NormalTypeEnvironments
  RawTypeSubstitution NormalizedNativeProfile.

Module NormalizedEnvironmentSafety.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalFormAlgebra.NormalFormAlgebra
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedGradeSupport.NormalizedGradeSupport
  NormalTypeEnvironments.NormalTypeEnvironments
  RawTypeSubstitution.RawTypeSubstitution
  NormalizedNativeProfile.NormalizedNativeProfile.

Definition ConvertibleSub {k n} (G : Ctx nat k) (D : Ctx nat n)
  (sigma : Fin k -> Term nat n) : Prop := forall i, exists T,
  @Typing.typ nat RankSorts n D (sigma i) T /\
  def_equiv nat n T (replace sigma (G !! i)).

Theorem convertible_substitution k (G : Ctx nat k) :
  @Preservation.wf nat RankSorts k G -> forall n (D : Ctx nat n) sigma,
  ConvertibleSub G D sigma -> TypedSub G D sigma.
Proof.
  intro W; induction W as [|k G A a WG IH PA]; intros n D sigma H.
  - intro i; dependent elimination i.
  - assert (HT : TypedSub G D (fun i=>sigma (fsucc i))).
    { apply IH; intro i; destruct (H (fsucc i)) as [T [PT ET]].
      exists T; split; [exact PT|].
      cbn [index] in ET; unfold shift in ET; rewrite replace_rename in ET; exact ET. }
    intro i; dependent elimination i as [fzero|fsucc i].
    + destruct (H fzero) as [T [PT ET]].
      eapply Typing.typ_conv with (T:=T) (ℓ:=a); [exact PT| |exact ET].
      cbn [index]; unfold shift; rewrite replace_rename.
      change (@Typing.typ nat RankSorts n D
        (replace (fun i=>sigma (fsucc i)) A)
        (replace (fun i=>sigma (fsucc i)) (𝓤 a))).
      eapply typing_replace; eassumption.
    + cbn [index]; unfold shift; rewrite replace_rename; apply HT.
Qed.

Theorem normal_environment_typed r k n (G : Ctx nat k) (D : Ctx nat n) sigma :
  wf G -> Environment r G D sigma -> TypedSub G D sigma.
Proof.
  intros WG E; destruct (proj1 original_typing _ _ WG) as [NG].
  apply convertible_substitution; [exact NG|].
  intro i; destruct (environment_typed _ _ _ _ E i) as [T [ET [PT]]].
  exists T; split; [exact (typed_original _ _ _ _ PT)|].
  symmetry; eapply readback_equiv; eapply replacement_readback;
    [exact (proj1 judgment_normality _ _ WG i)|exact (environment_normal _ _ _ _ E)|exact ET].
Qed.

Theorem raw_environment_native r k n (G : Ctx nat k) (D : Ctx nat n) sigma tau ds :
  wf G -> RawEnvironment r G D sigma tau ds -> TypedSub G D sigma.
Proof.
  intros WG E; destruct (proj1 original_typing _ _ WG) as [NG].
  apply convertible_substitution; [exact NG|].
  intro i; destruct (raw_environment_typed _ _ _ _ _ _ E i) as [T [ET [PT]]].
  exists T; split; [exact (typed_original _ _ _ _ PT)|].
  symmetry; eapply readback_equiv; eapply transported_readback;
    [exact (proj2 (quote_normal _ _ (proj1 judgment_normality _ _ WG i)))|
     exact (raw_environment_reads _ _ _ _ _ _ E)|exact ET].
Qed.

Lemma normal_rank_safe n (t : Term nat n) : normalb t=true ->
  forall (G : Ctx nat n) R, RankSafe G t R.
Proof.
  induction t; intro H; intros G R; cbn [RankSafe]; try exact I.
  - apply andb_true_iff in H as [HA HB]; split; [apply IHt1|apply IHt2]; assumption.
  - apply andb_true_iff in H as [HA HB]; split; [apply IHt1|apply IHt2]; assumption.
  - change (normalb t1 && normalb t2 && negb (isLambda t1)=true) in H.
    repeat rewrite andb_true_iff in H; destruct H as [[HF HU] HL].
    apply negb_true_iff in HL; split; [apply IHt1,HF|]; split; [apply IHt2,HU|].
    rewrite HL; discriminate.
Qed.

Lemma readback_lambda n (t u : Term nat n) d :
  readN t d=Some u -> isLambda t=true -> isLambda u=true.
Proof.
  intros E HL; destruct t; try discriminate; destruct d as [a|da db|w q].
  - destruct a; discriminate.
  - cbn [readN] in E; destruct (readN t1 da); [|discriminate].
    destruct (readN t2 db); inversion E; reflexivity.
  - cbn [readN] in E; rewrite lambda_no_witness in E; discriminate.
Qed.

Lemma substituted_image_rank k n (G : Ctx nat k) (D : Ctx nat n) sigma r i :
  @Preservation.wf nat RankSorts n D -> TypedSub G D sigma ->
  Classified r G (G !! i) -> forall q, TypeRank D (sigma i) q -> q<=r.
Proof.
  intros WD ES [a [Ha [PA]]] q HQ.
  assert (HS : TypeRank G (var i) a).
  { exists (G !! i); split; [constructor|exact (typed_original _ _ _ _ PA)]. }
  pose proof (type_rank_replace G D sigma (var i) a ES HS) as HR.
  change (TypeRank D (sigma i) a) in HR.
  assert (a=q) by (eapply type_rank_unique; eassumption); lia.
Qed.

Theorem normal_environment_safe r k n (G : Ctx nat k) (D : Ctx nat n) sigma :
  wf G -> wf D -> Environment r G D sigma -> SafeImages D sigma r.
Proof.
  intros WG WD E; destruct (proj1 original_typing _ _ WD) as [ND].
  pose proof (normal_environment_typed _ _ _ _ _ _ WG E) as ES.
  intro i; split.
  - apply normal_rank_safe,(environment_normal _ _ _ _ E).
  - intro HL; eapply substituted_image_rank; [exact ND|exact ES|].
    exact (environment_lambda _ _ _ _ E i HL).
Qed.

Theorem raw_environment_safe r k n (G : Ctx nat k) (D : Ctx nat n) sigma tau ds R :
  wf G -> wf D -> RawEnvironment r G D sigma tau ds -> r<=R ->
  (forall i, RankSafe D (sigma i) R) -> SafeImages D sigma R.
Proof.
  intros WG WD E HR HI; destruct (proj1 original_typing _ _ WD) as [ND].
  pose proof (raw_environment_native _ _ _ _ _ _ _ _ WG E) as ES.
  intro i; split; [apply HI|].
  intros HL q HQ.
  assert (HLN : isLambda (tau i)=true).
  { eapply readback_lambda; [exact (raw_environment_reads _ _ _ _ _ _ E i)|exact HL]. }
  pose proof (environment_lambda _ _ _ _ (normalized_environment _ _ _ _ _ _ E) i HLN) as HC.
  pose proof (substituted_image_rank _ _ _ _ _ _ _ ND ES HC _ HQ); lia.
Qed.

Theorem normal_replacement_safe r k n (G : Ctx nat k) (D : Ctx nat n)
  sigma t T (P : typ G t T) R :
  wf D -> Environment r G D sigma -> r<=R -> typ_supported R P ->
  RankSafe D (replace sigma t) R.
Proof.
  intros WD E HR HP.
  pose (WG := NormalizedTypeStructure.NormalizedTypeStructure.context_of_typ P).
  destruct (context_original _ _ _ _ P) as [NG].
  destruct (proj1 original_typing _ _ WD) as [ND].
  eapply safe_replace; [exact NG|exact ND|exact (typed_original _ _ _ _ P)|
    exact (normal_environment_typed _ _ _ _ _ _ WG E)| |exact (supported_rank_safe _ _ _ _ P R HP)].
  intro i; destruct (normal_environment_safe _ _ _ _ _ _ WG WD E i) as [HS HL].
  split; [eapply safe_monotone; eassumption|].
  intros H q HQ; pose proof (HL H q HQ); lia.
Qed.

Theorem raw_replacement_safe r k n (G : Ctx nat k) (D : Ctx nat n)
  sigma tau ds t T (P : typ G t T) R :
  wf D -> RawEnvironment r G D sigma tau ds -> r<=R -> typ_supported R P ->
  (forall i, RankSafe D (sigma i) R) -> RankSafe D (replace sigma t) R.
Proof.
  intros WD E HR HP HI.
  pose (WG := NormalizedTypeStructure.NormalizedTypeStructure.context_of_typ P).
  destruct (context_original _ _ _ _ P) as [NG].
  destruct (proj1 original_typing _ _ WD) as [ND].
  eapply safe_replace; [exact NG|exact ND|exact (typed_original _ _ _ _ P)|
    exact (raw_environment_native _ _ _ _ _ _ _ _ WG E)|
    exact (raw_environment_safe _ _ _ _ _ _ _ _ _ WG WD E HR HI)|
    exact (supported_rank_safe _ _ _ _ P R HP)].
Qed.

End NormalizedEnvironmentSafety.
Print Assumptions NormalizedEnvironmentSafety.convertible_substitution.
Print Assumptions NormalizedEnvironmentSafety.normal_environment_typed.
Print Assumptions NormalizedEnvironmentSafety.raw_environment_native.
Print Assumptions NormalizedEnvironmentSafety.normal_rank_safe.
Print Assumptions NormalizedEnvironmentSafety.readback_lambda.
Print Assumptions NormalizedEnvironmentSafety.substituted_image_rank.
Print Assumptions NormalizedEnvironmentSafety.normal_environment_safe.
Print Assumptions NormalizedEnvironmentSafety.raw_environment_safe.
Print Assumptions NormalizedEnvironmentSafety.normal_replacement_safe.
Print Assumptions NormalizedEnvironmentSafety.raw_replacement_safe.
