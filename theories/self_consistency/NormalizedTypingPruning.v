(** Prune every ignored weak-readback payload in actual auxiliary typing
    data. The original six-rule checker/strong certificates are untouched.
    All remaining script fields have a common bound derived from term fields
    and grade support; no bound on arbitrary ignored payloads is assumed. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Greedy.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationReadback PositiveNormalizationSerialization
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedGradeSupport NormalizedTypingMemory
  NormalizedNativeProfile SubstitutedFieldResources NormalTypeEnvironments
  ReadbackScriptBounds PositiveNormalizationReductionProfile.

Module NormalizedTypingPruning.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedGradeSupport.NormalizedGradeSupport
  NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedNativeProfile.NormalizedNativeProfile
  SubstitutedFieldResources.SubstitutedFieldResources
  NormalTypeEnvironments.NormalTypeEnvironments
  ReadbackScriptBounds.ReadbackScriptBounds
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile.

Lemma pruned_read n (t u : Term nat n) d : readN t d=Some u -> readN t (trim d)=Some u.
Proof. rewrite (proj1 (proj1 trim_readback _ _ _)); trivial. Qed.

Fixpoint prune_context {n G} (W : @wf n G) : wf G :=
  match W with
  | wf_empty=>wf_empty
  | wf_extend G A a PA HA=>wf_extend G A a (prune_typing PA) HA
  end
with prune_typing {n G t T} (P : @typ n G t T) : typ G t T :=
  match P with
  | typ_sort G i W=>typ_sort G i (prune_context W)
  | typ_variable G i W=>typ_variable G i (prune_context W)
  | typ_product G Ann B A da a b PA HR PB=>
      typ_product G Ann B A (trim da) a b (prune_typing PA)
        (pruned_read _ _ _ _ HR) (prune_typing PB)
  | typ_lambda G Ann t A B da a b PAnn HR PA PB HNB Pt=>
      typ_lambda G Ann t A B (trim da) a b (prune_typing PAnn)
        (pruned_read _ _ _ _ HR) (prune_typing PA) (prune_typing PB) HNB (prune_typing Pt)
  | typ_application G f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR EC=>
      typ_application G f u A B C (trim du) U a b (trim dc)
        (prune_typing Pf) (prune_typing Pu) (prune_typing PUN)
        (prune_typing PA) (prune_typing PB) (prune_typing PC) HNC
        (pruned_read _ _ _ _ HR) (pruned_read _ _ _ _ EC)
  end.

Theorem pruning_memory :
  (forall n (G : Ctx nat n) (W : wf G),context_memory (prune_context W)=context_memory W) /\
  (forall n (G : Ctx nat n) t T (P : typ G t T),typing_memory (prune_typing P)=typing_memory P).
Proof.
  apply judgment_induction; intros; cbn [prune_context prune_typing context_memory typing_memory]; congruence.
Qed.

Theorem pruning_fields :
  (forall n (G : Ctx nat n) (W : wf G),context_fields (prune_context W)=context_fields W) /\
  (forall n (G : Ctx nat n) t T (P : typ G t T),typing_fields (prune_typing P)=typing_fields P).
Proof.
  apply judgment_induction; intros; cbn [prune_context prune_typing context_fields typing_fields]; congruence.
Qed.

Theorem pruning_support :
  (forall n (G : Ctx nat n) (W : wf G) R,wf_supported R W -> wf_supported R (prune_context W)) /\
  (forall n (G : Ctx nat n) t T (P : typ G t T) R,
    typ_supported R P -> typ_supported R (prune_typing P)).
Proof.
  apply judgment_induction; intros; cbn [prune_context prune_typing wf_supported typ_supported] in *;
    intuition eauto.
Qed.

Fixpoint context_scripts {n G} (W : @wf n G) : nat :=
  match W with wf_empty=>0|wf_extend _ _ _ PA _=>typing_scripts PA end
with typing_scripts {n G t T} (P : @typ n G t T) : nat :=
  match P with
  | typ_sort _ _ W | typ_variable _ _ W=>context_scripts W
  | typ_product _ _ _ _ da _ _ PA _ PB=>
      Nat.max (code_size (encodeN da)) (Nat.max (typing_scripts PA) (typing_scripts PB))
  | typ_lambda _ _ _ _ _ da _ _ PAnn _ PA PB _ Pt=>
      Nat.max (code_size (encodeN da)) (Nat.max (typing_scripts PAnn)
        (Nat.max (typing_scripts PA) (Nat.max (typing_scripts PB) (typing_scripts Pt))))
  | typ_application _ _ _ _ _ _ du _ _ _ dc Pf Pu PUN PA PB PC _ _ _=>
      Nat.max (code_size (encodeN du)) (Nat.max (code_size (encodeN dc))
        (Nat.max (typing_scripts Pf) (Nat.max (typing_scripts Pu) (Nat.max (typing_scripts PUN)
          (Nat.max (typing_scripts PA) (Nat.max (typing_scripts PB) (typing_scripts PC)))))))
  end.

Lemma field_script n (G : Ctx nat n) t T (P : typ G t T) R M d N :
  typ_supported R P -> nodes t<=M -> 1<=M -> readN t d=Some N ->
  code_size (encodeN (trim d))<=script_cap R M.
Proof.
  intros HP HM HMpos ER.
  assert (HB : tower (S R) (2*nodes t+2)<=field_cap R M).
  { unfold field_cap; apply tower_monotone; nia. }
  assert (Hprof : Profile t (field_cap R M) (field_cap R M)).
  { eapply profile_mono; [exact HB|exact HB|exact (supported_profile _ _ _ _ P R HP)]. }
  exact (proj2 (trimmed_field n t N d R M ltac:(nia) HMpos Hprof ER)).
Qed.

Lemma substitution_script n (G : Ctx nat n) A B U a b (PA : typ G A (𝓤 a))
  (PB : typ (G & A) B (𝓤 b)) (PU : typ G U A) R M d C :
  typ_supported R PB -> a<=R -> normalb A=true -> normalb U=true ->
  nodes B<=M -> nodes U<=M -> 1<=M -> readN (subst B U) d=Some C ->
  code_size (encodeN (trim d))<=script_cap R M.
Proof.
  intros HP Ha HA HU HB HUs HM ER.
  pose proof (single_environment a n G A U a PA HA PU HU (Nat.le_refl a)) as E.
  assert (HI : forall i,nodes (@push nat 0 n U i)<=M).
  { intro i; dependent elimination i; cbn [push fin_match nodes]; assumption. }
  pose proof (normal_replacement_profile a (S n) n (G & A) G (@push nat 0 n U)
    B (𝓤 b) PB R M (context_of_typ PU) E Ha HP HB HM HI) as Hprof.
  change (Profile (subst B U) (field_cap R M) (field_cap R M)) in Hprof.
  assert (HS : nodes (subst B U)<=M*M).
  { eapply Nat.le_trans; [apply nodes_subst|apply Nat.mul_le_mono; assumption]. }
  exact (proj2 (trimmed_field _ _ _ d R M HS HM Hprof ER)).
Qed.

Lemma subject_field n (G : Ctx nat n) t T (P : typ G t T) : nodes t<=typing_fields P.
Proof. destruct P; cbn [typing_fields]; lia. Qed.

Theorem pruned_scripts_bound :
  (forall n (G : Ctx nat n) (W : wf G) R M,
    wf_supported R W -> context_fields W<=M -> 1<=M ->
    context_scripts (prune_context W)<=script_cap R M) /\
  (forall n (G : Ctx nat n) t T (P : typ G t T) R M,
    typ_supported R P -> typing_fields P<=M -> 1<=M ->
    typing_scripts (prune_typing P)<=script_cap R M).
Proof.
  apply judgment_induction.
  - intros; cbn [prune_context context_scripts]; lia.
  - intros n G A a PA IH HA R M [Ha HP] HF HM.
    cbn [prune_context context_scripts]; apply IH; assumption.
  - intros n G i W IH R M [Hi HW] HF HM.
    cbn [prune_typing typing_scripts]; apply IH; try assumption.
    cbn [typing_fields] in HF; lia.
  - intros n G i W IH R M HW HF HM.
    cbn [prune_typing typing_scripts]; apply IH; try assumption.
    cbn [typing_fields] in HF; lia.
  - intros n G Ann B A da a b PA IHA HR PB IHB R M [Hab [HA HB]] HF HM.
    change (Nat.max (nodes (Π Ann B)) (Nat.max 1
      (Nat.max (nodes A) (Nat.max (typing_fields PA) (typing_fields PB))))<=M) in HF.
    cbn [prune_typing typing_scripts]; repeat apply Nat.max_lub.
    + apply (field_script _ _ _ _ PA R M _ _ HA ltac:(cbn [nodes] in HF; lia) HM HR).
    + apply IHA; try assumption; lia.
    + apply IHB; try assumption; lia.
  - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt R M
      [Hab [HAnn [HA [HB Ht]]]] HF HM.
    cbn [typing_fields] in HF.
    cbn [prune_typing typing_scripts]; repeat apply Nat.max_lub.
    + apply (field_script _ _ _ _ PAnn R M _ _ HAnn ltac:(cbn [nodes] in HF; lia) HM HR).
    + apply IHAnn; try assumption; lia.
    + apply IHA; try assumption; lia.
    + apply IHB; try assumption; lia.
    + apply IHt; try assumption; lia.
  - intros n G f u A B C du U a b dc Pf IHf Pu IHu PUN IHUN PA IHA PB IHB PC IHC HNC HR EC R M
      [Hab [Hf [Hu [HUN [HA [HB HC]]]]]] HF HM.
    change (Nat.max (nodes (app f u)) (Nat.max (nodes C)
      (Nat.max (typing_fields Pf) (Nat.max (typing_fields Pu) (Nat.max (typing_fields PUN)
        (Nat.max (typing_fields PA) (Nat.max (typing_fields PB) (typing_fields PC)))))))<=M) in HF.
    assert (NPU : nodes U<=M).
    { pose proof (subject_field _ _ _ _ PUN); lia. }
    assert (NB : nodes B<=M).
    { pose proof (subject_field _ _ _ _ PB); lia. }
    cbn [prune_typing typing_scripts]; repeat apply Nat.max_lub.
    + apply (field_script _ _ _ _ Pu R M _ _ Hu ltac:(cbn [nodes] in HF; lia) HM HR).
    + eapply (substitution_script n G A B U a b PA PB PUN R M dc C);
        [exact HB|lia|exact (type_normal _ _ _ _ Pu)|
        exact (proj1 (proj1 NormalizationReadbackScripts.NormalizationReadbackScripts.readback_formed _ _ _ _ HR))|
        exact NB|exact NPU|exact HM|exact EC].
    + apply IHf; try assumption; lia.
    + apply IHu; try assumption; lia.
    + apply IHUN; try assumption; lia.
    + apply IHA; try assumption; lia.
    + apply IHB; try assumption; lia.
    + apply IHC; try assumption; lia.
Qed.

End NormalizedTypingPruning.
Print Assumptions NormalizedTypingPruning.pruned_read.
Print Assumptions NormalizedTypingPruning.pruning_memory.
Print Assumptions NormalizedTypingPruning.pruning_fields.
Print Assumptions NormalizedTypingPruning.pruning_support.
Print Assumptions NormalizedTypingPruning.field_script.
Print Assumptions NormalizedTypingPruning.substitution_script.
Print Assumptions NormalizedTypingPruning.subject_field.
Print Assumptions NormalizedTypingPruning.pruned_scripts_bound.
