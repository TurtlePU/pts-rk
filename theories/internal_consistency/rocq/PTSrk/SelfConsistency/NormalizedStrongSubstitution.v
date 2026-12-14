(** Admission of ORIGINAL strong substitution workers from auxiliary typing.
    All original N/A/W certificate fields are processed and checked. The
    callback premise is application correctness at the same rank. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationStratified PositiveNormalizationReadback PositiveNormalizationEvaluation
  NormalizationReadbackScripts NormalTypeEnvironments NormalizedTypeJudgments
  NormalizedHereditarySubstitution NormalizedTypeReduction StrongSubstitutionEnvironment.

Module NormalizedStrongSubstitution.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationStratified.PositiveNormalizationStratified
  PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationEvaluation.PositiveNormalizationEvaluation
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalTypeEnvironments.NormalTypeEnvironments NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedHereditarySubstitution.NormalizedHereditarySubstitution
  NormalizedTypeReduction.NormalizedTypeReduction
  StrongSubstitutionEnvironment.StrongSubstitutionEnvironment.

Definition AppCorrect r (ap : AppWorker) : Prop :=
  forall n (G : Ctx nat n) f u A B df du s,
  s<=r -> wf G -> typ G f (Π A B) -> typ G u A -> typ G (Π A B) (𝓤 s) ->
  checkN f df=true -> checkN u du=true ->
  exists d, ap n df f u du=Some d /\ checkN (app f u) d=true.

Definition NormalSpec r (sb : SubWorker) d : Prop :=
  forall m n (t : Term nat (S m+n)) (G : Ctx nat (S m+n)) (D : Ctx nat (m+n)) T u U du,
  wf D -> StrongEnvironment r m n G D u U -> typ G t T -> readN u du=Some U ->
  checkN t d=true -> checkN u du=true ->
  exists d',sb m n d t u du=Some d' /\ checkN (t ◁ᵢ u) d'=true.
Definition SubCorrect r (sb : SubWorker) := forall d,NormalSpec r sb d.
Definition AtomicSpec r (ap : AppWorker) d : Prop :=
  forall m n (t : Term nat (S m+n)) (G : Ctx nat (S m+n)) (D : Ctx nat (m+n)) T u U du,
  wf D -> StrongEnvironment r m n G D u U -> typ G t T -> readN u du=Some U ->
  checkA t d=true -> checkN u du=true ->
  exists d', subA_with ap d t u du=Some d' /\
    match d' with
    | inl q=>checkA (t ◁ᵢ u) q=true
    | inr q=>checkN (t ◁ᵢ u) q=true /\ Classified r G T
    end.
Definition StepSpec r (ap : AppWorker) d : Prop :=
  forall m n (t : Term nat (S m+n)) (G : Ctx nat (S m+n)) (D : Ctx nat (m+n)) T u U du,
  wf D -> StrongEnvironment r m n G D u U -> typ G t T -> readN u du=Some U ->
  checkW t d=true -> checkN u du=true ->
  exists d',subW_with ap d t u du=Some d' /\ checkW (t ◁ᵢ u) d'=true.

Lemma witness_preserves w n (G : Ctx nat n) t v T :
  typ G t T -> witness_target t w=Some v -> inhabited (typ G v T).
Proof.
  intros P E; exact (step_preserves _ _ _
    (RkEval.head_step_sound _ _ (witness_target_head_step _ _ _ _ E)) _ _ P).
Qed.

Theorem substitution_with_correct bound ap : AppCorrect bound ap ->
  (forall d,NormalSpec bound (sub_worker ap) d) /\
  (forall d,AtomicSpec bound ap d) /\ (forall d,StepSpec bound ap d).
Proof.
  intro HAP; apply certificates_induction; unfold NormalSpec,AtomicSpec,StepSpec,sub_worker.
  - intros a IH m n t G D T u U du WD E PT ER HC HUC.
    destruct (IH m n t G D T u U du WD E PT ER HC HUC) as [[a'|d'] [EA HA]].
    + exists (NAtomic a'); split; [cbn [subN_with]; now rewrite EA|exact HA].
    + exists d'; split; [cbn [subN_with]; now rewrite EA|exact (proj1 HA)].
  - intros da IHA db IHB m n t G D T u U du WD E PT ER HC HUC.
    destruct t; try discriminate; apply andb_true_iff in HC as [HAnn Hbody].
    dependent elimination PT as [typ_lambda G Ann body A B dAnn a b PAnn RAnn PA PB HNB Pbody].
    destruct (IHA m n Ann G D (𝓤 a) u U du WD E PAnn ER HAnn HUC) as [da' [EA HA]].
    pose proof (proj1 (proj1 readback_formed _ _ _ _ RAnn)) as HNA.
    destruct (lifted_environment _ _ _ _ _ _ _ _ _ _ E ER WD PA HNA) as [A' [[WL] EL]].
    destruct (IHB (S m) n body (G & A) (D & A') B u U du WL EL Pbody ER Hbody HUC)
      as [db' [EB HB]].
    exists (NLambda da' db'); split.
    + cbn [subN_with]; now rewrite EA,EB.
    + change (checkN (@subst_at nat m n Ann u) da' &&
        checkN (@subst_at nat (S m) n body u) db'=true); now rewrite HA,HB.
  - intros w IHW dn IHN m n t G D T u U du WD E PT ER HC HUC.
    cbn [checkN] in HC; destruct (witness_target t w) as [v|] eqn:ET; try discriminate.
    apply andb_true_iff in HC as [HW HN].
    destruct (witness_preserves _ _ _ _ _ _ PT ET) as [PV].
    destruct (IHW m n t G D T u U du WD E PT ER HW HUC) as [w' [EW HW']].
    destruct (IHN m n v G D T u U du WD E PV ER HN HUC) as [dn' [EN HN']].
    exists (NExpand w' dn'); split.
    + cbn [subN_with]; now rewrite ET,EW,EN.
    + cbn [checkN]; rewrite (witness_target_sub_with ap w m n t u du w' EW),ET.
      cbn [option_map]; now rewrite HW',HN'.
  - intros m n t G D T u U du WD E PT ER HC HUC.
    destruct t; try discriminate; exists (inl ASort); split; reflexivity.
  - intros m n t G D T u U du WD E PT ER HC HUC.
    destruct t; try discriminate.
    destruct (cut_variable m n f) as [i|] eqn:EI.
    + exists (inl AVar); split; [cbn [subA_with]; now rewrite EI|].
      rewrite (cut_variable_unselected m n f i u EI); reflexivity.
    + apply cut_variable_selected in EI; subst f.
      exists (inr du); split.
      * cbn [subA_with].
        assert (ES : cut_variable m n (@division m n)=None).
        { clear; induction m; simpl; auto; now rewrite IHm. }
        now rewrite ES.
      * split.
        -- rewrite selected_substitution,(proj1 checks_rename); exact HUC.
        -- dependent elimination PT; exact (strong_selected _ _ _ _ _ _ _ E).
  - intros da IHA db IHB m n t G D T u U du WD E PT ER HC HUC.
    destruct t; try discriminate; apply andb_true_iff in HC as [HAnn Hbody].
    dependent elimination PT as [typ_product G Ann body A dAnn a b PAnn RAnn Pbody].
    destruct (IHA m n Ann G D (𝓤 a) u U du WD E PAnn ER HAnn HUC) as [da' [EA HA]].
    destruct (NormalizedTypeStructure.NormalizedTypeStructure.body_domain _ _ _ _ _ Pbody) as [aN PA].
    pose proof (proj1 (proj1 readback_formed _ _ _ _ RAnn)) as HNA.
    destruct (lifted_environment _ _ _ _ _ _ _ _ _ _ E ER WD PA HNA) as [A' [[WL] EL]].
    destruct (IHB (S m) n body (G & A) (D & A') (𝓤 b) u U du WL EL Pbody ER Hbody HUC)
      as [db' [EB HB]].
    exists (inl (AProduct da' db')); split.
    + cbn [subA_with]; now rewrite EA,EB.
    + change (checkN (@subst_at nat m n Ann u) da' &&
        checkN (@subst_at nat (S m) n body u) db'=true); now rewrite HA,HB.
  - intros df IHF dx IHX m n t G D T u U du WD E PT ER HC HUC.
    destruct t; try discriminate; apply andb_true_iff in HC as [Hf Hx].
    dependent elimination PT as [typ_application G f x A B C dxold X a b dC
      PF PX PXN PA PB PC HNC RX RC].
    destruct (IHF m n f G D (Π A B) u U du WD E PF ER Hf HUC) as [[df'|q] [EF HF]].
    + destruct (IHX m n x G D A u U du WD E PX ER Hx HUC) as [dx' [EX HX]].
      exists (inl (AApplication df' dx')); split.
      * cbn [subA_with]; now rewrite EF,EX.
      * change (checkA (f ◁ᵢ u) df' && checkN (x ◁ᵢ u) dx'=true); now rewrite HF,HX.
    + destruct HF as [HQ CB].
      destruct (IHX m n x G D A u U du WD E PX ER Hx HUC) as [dx' [EX HX]].
      destruct (application_transport _ _ _ _ _ _ _ _ _ _ _ _ E ER WD PF PX CB)
        as [A' [B' [[PF'] [[PX'] [s [HS [PS']]]]]]].
      destruct (HAP (m+n) D (f ◁ᵢ u) (x ◁ᵢ u) A' B' q dx' s HS WD PF' PX' PS' HQ HX)
        as [d [ED HD]].
      exists (inr d); split.
      * cbn [subA_with]; now rewrite EF,EX,ED.
      * split; [exact HD|].
        destruct (product_grade_bound _ _ _ _ _ _ _ CB (type_normal _ _ _ _ PX) PA PB) as [_ Hb].
        exists b; split; [exact Hb|constructor; exact PC].
  - intros da IHA dx IHX m n t G D T u U du WD E PT ER HC HUC.
    destruct t; try discriminate; destruct t1; try discriminate.
    apply andb_true_iff in HC as [HAnn Hx].
    dependent elimination PT as [typ_application G f x A B C dxold X a b dC
      PF PX PXN PA PB PC HNC RX RC].
    dependent elimination PF as [typ_lambda G Ann body A B dAnn aN bN PAnn RAnn PAN PBN HNB Pbody].
    destruct (IHA m n Ann G D (𝓤 aN) u U du WD E PAnn ER HAnn HUC) as [da' [EA HA]].
    destruct (IHX m n x G D A u U du WD E PX ER Hx HUC) as [dx' [EX HX]].
    exists (WBeta da' dx'); split.
    + cbn [subW_with]; now rewrite EA,EX.
    + change (checkN (Ann ◁ᵢ u) da' && checkN (x ◁ᵢ u) dx'=true); now rewrite HA,HX.
  - intros w IH m n t G D T u U du WD E PT ER HC HUC.
    destruct t; try discriminate.
    dependent elimination PT as [typ_application G f x A B C dxold X a b dC
      PF PX PXN PA PB PC HNC RX RC].
    destruct (IH m n f G D (Π A B) u U du WD E PF ER HC HUC) as [w' [EW HW]].
    exists (WFunction w'); split; [cbn [subW_with]; now rewrite EW|exact HW].
Qed.

End NormalizedStrongSubstitution.
Print Assumptions NormalizedStrongSubstitution.witness_preserves.
Print Assumptions NormalizedStrongSubstitution.substitution_with_correct.
