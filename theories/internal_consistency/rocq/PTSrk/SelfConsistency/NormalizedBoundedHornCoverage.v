(** The finite rule universe covers every actual auxiliary witness from
    three explicit maxima: grades, all typing fields, and all premise scopes.
    This closes local coding without assuming an expanded proof-tree size. *)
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
  NormalizedGradeSupport NormalizedRedexAllowance NormalizedMemoryDescent
  NormalTypeEnvironments NormalizedEnvironmentAllowance
  NormalizedHornRules NormalizedHornCoverage NormalizedHornUniverse
  NormalizedReadbackHornBounds NormalizedReadbackTableResources NormalizedHornFieldBounds.
Module NormalizedBoundedHornCoverage.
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
  NormalizedMemoryDescent.NormalizedMemoryDescent NormalTypeEnvironments.NormalTypeEnvironments
  NormalizedEnvironmentAllowance.NormalizedEnvironmentAllowance
  NormalizedHornRules.NormalizedHornRules NormalizedHornCoverage.NormalizedHornCoverage
  NormalizedHornUniverse.NormalizedHornUniverse NormalizedReadbackHornBounds.NormalizedReadbackHornBounds
  NormalizedReadbackTableResources.NormalizedReadbackTableResources.
Import ListNotations.

Import NormalizedHornFieldBounds.NormalizedHornFieldBounds.

Ltac split_bounds := repeat match goal with
  | H:Nat.max _ _<=_ |- _=>apply Nat.max_lub_iff in H as [? ?]
  end.

Ltac local_code R K F H :=
  unfold allowed,local_budget;
  cbn [encode_instance ExplicitRuleCodes.encode_list code_size];
  repeat match goal with
  | |- context [code_size (encode_term ?t)] =>
    let z:=fresh "z" in let E:=fresh "Ecode" in let HT:=fresh "HTcode" in
    remember (code_size (encode_term t)) as z eqn:E;
    assert (HT:z<=term_cap R K F) by (subst z;apply term_code;lia)
  end;
  written_nat_bounds;lia.

Theorem complete :
  (forall n (G:Ctx nat n) (W:wf G) R K F,
    wf_supported R W -> context_scopes W<=K -> context_fields W<=F ->
    derivable (allowed R K F (profile_cap R F)) (context G)) /\
  (forall n (G:Ctx nat n) t T (P:typ G t T) R K F,
    typ_supported R P -> typing_scopes P<=K -> typing_fields P<=F ->
    derivable (allowed R K F (profile_cap R F)) (typing G t T)).
Proof.
  apply judgment_induction.
  - intros R K F _ _ _;apply (use_instance _ HEmpty);[local_code R K F (profile_cap R F)|reflexivity|constructor].
  - intros n G A a PA IH HA R K F HP HK HF.
    cbn [wf_supported] in HP;destruct HP as [Har HP].
    cbn [context_scopes] in HK;change (typing_fields PA<=F) in HF;split_bounds.
    destruct (proj2 supported_literals _ _ _ _ PA R HP) as [HG [HLA _]].
    pose proof (subject_fields _ _ _ _ PA) as HNA.
    pose proof (context_bound _ _ _ _ PA (context_of_typ PA)) as HWF.
    pose proof (bounded_context_code _ _ (context_of_typ PA) R K F ltac:(lia) HG ltac:(lia)) as HGC.
    apply (use_instance _ (HExtend G A a));[local_code R K F (profile_cap R F)|exact HA|].
    constructor;[apply IH;assumption||lia|constructor].
  - intros n G i W IH R K F HP HK HF.
    cbn [typ_supported] in HP;destruct HP as [Hi HP].
    cbn [typing_scopes] in HK;cbn [typing_fields] in HF;split_bounds.
    pose proof (proj1 supported_literals _ _ W R HP) as HG.
    pose proof (bounded_context_code _ _ W R K F ltac:(lia) HG ltac:(lia)) as HGC.
    apply (use_instance _ (HSort G i));[local_code R K F (profile_cap R F)|reflexivity|].
    constructor;[apply IH;assumption||lia|constructor].
  - intros n G i W IH R K F HP HK HF.
    change (wf_supported R W) in HP;cbn [typing_scopes] in HK;cbn [typing_fields] in HF;split_bounds.
    pose proof (proj1 supported_literals _ _ W R HP) as HG.
    pose proof (bounded_context_code _ _ W R K F ltac:(lia) HG ltac:(lia)) as HGC.
    pose proof (index_scope _ i);pose proof (fin_number_indexSize _ i).
    apply (use_instance _ (HVariable G i));[local_code R K F (profile_cap R F)|reflexivity|].
    constructor;[apply IH;assumption||lia|constructor].
  - intros n G Ann B A da a b PAnn IHAnn ER PB IHB R K F HP HK HF.
    cbn [typ_supported] in HP;destruct HP as [Hab [HAnn HB]].
    cbn [typing_scopes] in HK;cbn [typing_fields] in HF;split_bounds.
    destruct (proj2 supported_literals _ _ _ _ PAnn R HAnn) as [HG [HLAnn _]].
    destruct (proj2 supported_literals _ _ _ _ PB R HB) as [[_ HLA] [HLB _]].
    pose proof (subject_fields _ _ _ _ PAnn);pose proof (subject_fields _ _ _ _ PB).
    pose proof (typing_root _ _ _ _ PB).
    pose proof (context_bound _ _ _ _ PAnn (context_of_typ PAnn)) as HWF.
    pose proof (bounded_context_code _ _ (context_of_typ PAnn) R K F ltac:(lia) HG ltac:(lia)) as HGC.
    pose proof (subject_profile _ _ _ _ PAnn R F HAnn ltac:(lia)) as HProf.
    pose proof (pruned_script _ _ _ _ _ _ HProf ER) as HScript.
    change (code_size (encodeN (trim da))<=script_cap (profile_cap R F)) in HScript.
    apply (use_instance _ (HProduct G Ann B A (trim da) a b));[local_code R K F (profile_cap R F)|reflexivity|].
    constructor;[apply IHAnn;assumption||lia|].
    constructor;[apply readback_derivation;assumption||lia|].
    constructor;[apply IHB;assumption||lia|constructor].
  - intros n G Ann t A B da a b PAnn IHAnn ER PA IHA PB IHB HNB Pt IHt R K F HP HK HF.
    cbn [typ_supported] in HP;destruct HP as [Hab [HAnn [HA [HB Ht]]]].
    cbn [typing_scopes] in HK;cbn [typing_fields] in HF;split_bounds.
    destruct (proj2 supported_literals _ _ _ _ PAnn R HAnn) as [HG [HLAnn _]].
    destruct (proj2 supported_literals _ _ _ _ PA R HA) as [_ [HLA _]].
    destruct (proj2 supported_literals _ _ _ _ PB R HB) as [_ [HLB _]].
    destruct (proj2 supported_literals _ _ _ _ Pt R Ht) as [_ [HLt _]].
    pose proof (subject_fields _ _ _ _ PAnn);pose proof (subject_fields _ _ _ _ PA);
      pose proof (subject_fields _ _ _ _ PB);pose proof (subject_fields _ _ _ _ Pt).
    pose proof (typing_root _ _ _ _ PB).
    pose proof (context_bound _ _ _ _ PAnn (context_of_typ PAnn)) as HWF.
    pose proof (bounded_context_code _ _ (context_of_typ PAnn) R K F ltac:(lia) HG ltac:(lia)) as HGC.
    pose proof (subject_profile _ _ _ _ PAnn R F HAnn ltac:(lia)) as HProf.
    pose proof (pruned_script _ _ _ _ _ _ HProf ER) as HScript.
    change (code_size (encodeN (trim da))<=script_cap (profile_cap R F)) in HScript.
    apply (use_instance _ (HLambda G Ann t A B (trim da) a b));[local_code R K F (profile_cap R F)|exact HNB|].
    constructor;[apply IHAnn;assumption||lia|].
    constructor;[apply readback_derivation;assumption||lia|].
    constructor;[apply IHA;assumption||lia|].
    constructor;[apply IHB;assumption||lia|].
    constructor;[apply IHt;assumption||lia|constructor].
  - intros n G f u A B C du U a b dc Pf IHf Pu IHu PUN IHUN PA IHA PB IHB PC IHC HNC ER EC
      R K F HP HK HF.
    cbn [typ_supported] in HP;destruct HP as [Hab [HPf [HPu [HPUN [HPA [HPB HPC]]]]]].
    cbn [typing_scopes] in HK;cbn [typing_fields] in HF;split_bounds.
    destruct (proj2 supported_literals _ _ _ _ Pf R HPf) as [HG [HLf _]].
    destruct (proj2 supported_literals _ _ _ _ Pu R HPu) as [_ [HLu _]].
    destruct (proj2 supported_literals _ _ _ _ PUN R HPUN) as [_ [HLU _]].
    destruct (proj2 supported_literals _ _ _ _ PA R HPA) as [_ [HLA _]].
    destruct (proj2 supported_literals _ _ _ _ PB R HPB) as [_ [HLB _]].
    destruct (proj2 supported_literals _ _ _ _ PC R HPC) as [_ [HLC _]].
    pose proof (subject_fields _ _ _ _ Pf);pose proof (subject_fields _ _ _ _ Pu);
      pose proof (subject_fields _ _ _ _ PUN);pose proof (subject_fields _ _ _ _ PA);
      pose proof (subject_fields _ _ _ _ PB);pose proof (subject_fields _ _ _ _ PC).
    pose proof (typing_root _ _ _ _ PB).
    pose proof (context_bound _ _ _ _ Pf (context_of_typ Pf)) as HWF.
    pose proof (bounded_context_code _ _ (context_of_typ Pf) R K F ltac:(lia) HG ltac:(lia)) as HGC.
    pose proof (subject_profile _ _ _ _ Pu R F HPu ltac:(lia)) as HProf.
    pose proof (pruned_script _ _ _ _ _ _ HProf ER) as HScript.
    change (code_size (encodeN (trim du))<=script_cap (profile_cap R F)) in HScript.
    pose proof (type_normal _ _ _ _ Pf) as HNAB;apply andb_true_iff in HNAB as [HNA HNB].
    pose proof (proj1 (proj1 NormalizationReadbackScripts.NormalizationReadbackScripts.readback_formed _ _ _ _ ER)) as HNU.
    pose proof (substituted_profile _ _ _ _ _ _ _ PA PB PUN R F HNA HNB HNU ltac:(lia) ltac:(lia) ltac:(lia)) as HSub.
    pose proof (literal_subst B U) as HLitSub.
    assert (HLSub:maxRankLiteral (subst B U)<=R) by lia.
    pose proof (pruned_script _ _ _ _ _ _ HSub EC) as HScriptC.
    change (code_size (encodeN (trim dc))<=script_cap (profile_cap R F)) in HScriptC.
    apply (use_instance _ (HApplication G f u A B C (trim du) U a b (trim dc)));
      [local_code R K F (profile_cap R F)|exact HNC|].
    constructor;[apply IHf;assumption||lia|].
    constructor;[apply IHu;assumption||lia|].
    constructor;[apply IHUN;assumption||lia|].
    constructor;[apply IHA;assumption||lia|].
    constructor;[apply IHB;assumption||lia|].
    constructor;[apply IHC;assumption||lia|].
    constructor;[apply readback_derivation;assumption||lia|].
    constructor;[apply readback_derivation;assumption||lia|constructor].
Qed.
End NormalizedBoundedHornCoverage.
Print Assumptions NormalizedBoundedHornCoverage.complete.
