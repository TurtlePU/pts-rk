(** Uniform grade support throughout auxiliary typing data. In normal
    subjects, neutral spines inherit their classifier budget from context
    lookup. No auxiliary proof-tree height occurs in the bound. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds Rank Literals SortBounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationReadback NormalizationReadbackScripts
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypeViews NormalizedTypeRenaming
  NormalizedTypeClassifier NormalizedHereditarySubstitution NormalTypeEnvironments NormalizedSyntaxBounds.

Module NormalizedGradeSupport.
Import RankEstimate
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeViews.NormalizedTypeViews NormalizedTypeRenaming.NormalizedTypeRenaming
  NormalizedTypeClassifier.NormalizedTypeClassifier
  NormalizedHereditarySubstitution.NormalizedHereditarySubstitution
  NormalTypeEnvironments.NormalTypeEnvironments NormalizedSyntaxBounds.NormalizedSyntaxBounds.

Fixpoint wf_supported R {n G} (W : @wf n G) : Prop :=
  match W with
  | wf_empty=>True
  | wf_extend _ _ a P _=>a<=R /\ typ_supported R P
  end
with typ_supported R {n G t T} (P : @typ n G t T) : Prop :=
  match P with
  | typ_sort _ i W=>i<=R /\ wf_supported R W
  | typ_variable _ _ W=>wf_supported R W
  | typ_product _ _ _ _ _ a b PA _ PB=>
      Nat.max (S a) b<=R /\ typ_supported R PA /\ typ_supported R PB
  | typ_lambda _ _ _ _ _ _ a b PAnn _ PA PB _ Pt=>
      Nat.max (S a) b<=R /\ typ_supported R PAnn /\ typ_supported R PA /\
      typ_supported R PB /\ typ_supported R Pt
  | typ_application _ _ _ _ _ _ _ _ a b _ Pf Pu PUN PA PB PC _ _ _=>
      Nat.max (S a) b<=R /\ typ_supported R Pf /\ typ_supported R Pu /\
      typ_supported R PUN /\ typ_supported R PA /\ typ_supported R PB /\ typ_supported R PC
  end.

Theorem supported_mono :
  (forall n (G : Ctx nat n) (W : wf G),forall R S,R<=S -> wf_supported R W -> wf_supported S W) /\
  (forall n (G : Ctx nat n) t T (P : typ G t T),forall R S,R<=S -> typ_supported R P -> typ_supported S P).
Proof.
  apply judgment_induction; intros; cbn [wf_supported typ_supported] in *;
    intuition eauto; lia.
Qed.

Theorem supported_literals :
  (forall n (G : Ctx nat n) (W : wf G) R,
    wf_supported R W -> ContextLiterals G R) /\
  (forall n (G : Ctx nat n) t T (P : typ G t T) R,
    typ_supported R P -> ContextLiterals G R /\ maxRankLiteral t<=R /\ maxRankLiteral T<=R).
Proof.
  apply judgment_induction.
  - intros; exact I.
  - intros n G A a PA IH HN R [Ha HPA].
    destruct (IH R HPA) as [HG [HA HU]]; split; assumption.
  - intros n G i W IH R [Hi HW]; cbn [maxRankLiteral]; split; [apply IH,HW|]; split; lia.
  - intros n G i W IH R HW; pose proof (IH R HW) as HG.
    split; [exact HG|]; split; [cbn [maxRankLiteral]; lia|apply index_literal_bound,HG].
  - intros n G Ann B A da a b PA IHA HR PB IHB R [Hab [HPA HPB]].
    destruct (IHA R HPA) as [HG [HA HU]],(IHB R HPB) as [_ [HB HV]].
    split; [exact HG|]; cbn [maxRankLiteral] in *; split; lia.
  - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB PT IHT R
      [Hab [HPAnn [HPA [HPB HPT]]]].
    destruct (IHAnn R HPAnn) as [HG [HAnn HU]],(IHA R HPA) as [_ [HA _]],
      (IHB R HPB) as [_ [HB _]],(IHT R HPT) as [_ [Ht _]].
    split; [exact HG|]; cbn [maxRankLiteral]; split; lia.
  - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR EC R
      [Hab [HPF [HPU [HPUN [HPA [HPB HPC]]]]]].
    destruct (IHF R HPF) as [HG [HF _]],(IHU R HPU) as [_ [HU _]],(IHC R HPC) as [_ [HC _]].
    split; [exact HG|]; cbn [maxRankLiteral]; split; lia.
Qed.

Fixpoint neutral {n} (t : Term nat n) : bool :=
  match t with var _=>true | app f u=>neutral f && normalb u | _=>false end.

Lemma neutral_function n (f : Term nat n) : forall (G : Ctx nat n) A B,
  typ G f (Π A B) -> normalb f=true -> isLambda f=false -> neutral f=true.
Proof.
  induction f; intros G A B P HN HL.
  - dependent elimination P.
  - dependent elimination P.
  - reflexivity.
  - discriminate HL.
  - change (normalb f1 && normalb f2 && negb (isLambda f1)=true) in HN.
    repeat rewrite andb_true_iff in HN; destruct HN as [[HF HU] HNF]; apply negb_true_iff in HNF.
    dependent elimination P as [typ_application G f1 f2 A' B' C du U a b dc
      PF PU PUN PA PB PC HNC HR EC].
    cbn [neutral]; rewrite HU,andb_true_r; eapply IHf1; eassumption.
Qed.

Theorem neutral_bounds : forall n (G : Ctx nat n) t T,typ G t T -> neutral t=true ->
  forall R,ContextLiterals G R -> ContextGrades G R -> maxRankLiteral t<=R ->
    maxRankLiteral T<=R /\ (forall r,typ G T (𝓤 r) -> r<=R).
Proof.
  assert (H : (forall n (G : Ctx nat n),wf G -> True) /\
    (forall n (G : Ctx nat n) t T,typ G t T -> neutral t=true ->
      forall R,ContextLiterals G R -> ContextGrades G R -> maxRankLiteral t<=R ->
      maxRankLiteral T<=R /\ (forall r,typ G T (𝓤 r) -> r<=R))).
  { apply judgment_induction; try (intros; exact I).
    - intros n G i W IW HN; discriminate.
    - intros n G i W IW HN R HG HCG HL; split.
      + exact (index_literal_bound G R HG i).
      + intros r Q; destruct (HCG i) as [a [Ha [PA]]].
        pose proof (grade_unique _ _ _ _ _ PA Q); lia.
    - intros n G Ann B A da a b PA IHA HR PB IHB HN; discriminate.
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB PT IHT HN; discriminate.
    - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR EC
        HN R HG HCG HL.
      apply andb_true_iff in HN as [HF HU]; cbn [maxRankLiteral] in HL.
      destruct (IHF HF R HG HCG ltac:(lia)) as [HLP HGP].
      pose proof (readback_literals _ _ _ _ HR) as HLU.
      pose proof (readback_literals _ _ _ _ EC) as HLC.
      pose proof (literal_subst B U) as HLS.
      pose proof (type_normal _ _ _ _ PU) as HA.
      pose (PP:=typ_product G A B A (quote A) a b PA (proj2 (quote_normal _ _ HA)) PB).
      pose proof (HGP _ PP) as HGB.
      split; [cbn [maxRankLiteral] in HLP; lia|].
      intros r Q; pose proof (grade_unique _ _ _ _ _ PC Q); pose proof (Nat.le_max_r (S a) b); lia.
  }
  exact (proj2 H).
Qed.

Lemma context_grades_inverse n (G : Ctx nat n) A a R (PA : typ G A (𝓤 a)) :
  normalb A=true -> ContextGrades (G & A) R -> a<=R /\ ContextGrades G R.
Proof.
  intros HN HG; split.
  - destruct (HG fzero) as [b [Hb [PB]]].
    pose (PAs:=weakened _ _ _ _ PA _ _ PA HN).
    pose proof (grade_unique _ _ _ _ _ PAs PB); lia.
  - intro i; destruct (lookup_classifier n G (context_of_typ PA) i) as [b PB].
    destruct (HG (fsucc i)) as [c [Hc [PC]]].
    pose (PBs:=weakened _ _ _ _ PB _ _ PA HN).
    pose proof (grade_unique _ _ _ _ _ PBs PC) as E.
    exists b; split; [lia|constructor; exact PB].
Qed.

Lemma sort_classified R n (G : Ctx nat n) a : wf G -> Classified R G (𝓤 a).
Proof. intro W; exists 0; split; [lia|constructor; exact (typ_sort G a W)]. Qed.

Theorem normal_support :
  (forall n (G : Ctx nat n) (W : wf G),forall R,
    ContextLiterals G R -> ContextGrades G R -> wf_supported R W) /\
  (forall n (G : Ctx nat n) t T (P : typ G t T),forall R,
    ContextLiterals G R -> ContextGrades G R -> maxRankLiteral t<=R ->
    maxRankLiteral T<=R -> normalb t=true -> Classified R G T -> typ_supported R P).
Proof.
  apply judgment_induction.
  - intros; exact I.
  - intros n G A a PA IHA HNA R HL HG.
    destruct HL as [HL HA]; destruct (context_grades_inverse _ _ _ _ _ PA HNA HG) as [Ha HG'].
    split; [exact Ha|].
    apply IHA; try assumption; apply sort_classified; exact (context_of_typ PA).
  - intros n G i W IH R HG HCG HL HT HN HC; split; [exact HL|apply IH; assumption].
  - intros n G i W IH R HG HCG HL HT HN HC; apply IH; assumption.
  - intros n G Ann B A da a b PA IHA HR PB IHB R HG HCG HL HT HN HC.
    apply andb_true_iff in HN as [HAnn HB].
    pose proof (normal_read_identity _ _ _ _ HAnn HR) as EA; subst A.
    cbn [maxRankLiteral] in HL,HT; cbn [typ_supported].
    assert (HGA : ContextLiterals (G & Ann) R) by (split; [exact HG|lia]).
    assert (HCGA : ContextGrades (G & Ann) R).
    { apply context_grades_extend with (a:=a); try assumption; lia. }
    split; [exact HT|]; split.
    + apply IHA; try assumption; try (cbn [maxRankLiteral]; lia).
      apply sort_classified; exact (context_of_typ PA).
    + apply IHB; try assumption; try (cbn [maxRankLiteral]; lia).
      apply sort_classified; exact (context_of_typ PB).
  - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB PT IHT R HG HCG HL HT HN HC.
    apply andb_true_iff in HN as [HAnn Ht].
    pose proof (normal_read_identity _ _ _ _ HAnn HR) as EA; subst A.
    destruct HC as [r [Hr [PR]]].
    destruct (product_parts _ _ _ _ _ PR HAnn) as [a' b' PA' PB' Er].
    pose proof (grade_unique _ _ _ _ _ PA PA') as EA.
    pose proof (grade_unique _ _ _ _ _ PB PB') as EB.
    assert (Hab : Nat.max (S a) b<=R) by lia.
    cbn [maxRankLiteral] in HL,HT; cbn [typ_supported].
    assert (HGA : ContextLiterals (G & Ann) R) by (split; [exact HG|lia]).
    assert (HCGA : ContextGrades (G & Ann) R).
    { apply context_grades_extend with (a:=a); try assumption; lia. }
    split; [exact Hab|]; repeat split.
    + apply IHAnn; try assumption; try (cbn [maxRankLiteral]; lia).
      apply sort_classified; exact (context_of_typ PAnn).
    + apply IHA; try assumption; try (cbn [maxRankLiteral]; lia).
      apply sort_classified; exact (context_of_typ PA).
    + apply IHB; try assumption; try (cbn [maxRankLiteral]; lia).
      apply sort_classified; exact (context_of_typ PB).
    + apply IHT; try assumption; try lia.
      exists b; split; [lia|constructor; exact PB].
  - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR EC
      R HG HCG HL HT HN HC.
    change (normalb f && normalb u && negb (isLambda f)=true) in HN.
    repeat rewrite andb_true_iff in HN; destruct HN as [[HF HU] HNF]; apply negb_true_iff in HNF.
    pose proof (normal_read_identity _ _ _ _ HU HR) as EU; subst U.
    cbn [maxRankLiteral] in HL.
    destruct (neutral_bounds _ _ _ _ PF (neutral_function _ _ _ _ _ PF HF HNF) R HG HCG ltac:(lia))
      as [HLP HGP].
    pose proof (type_normal _ _ _ _ PF) as HNP; apply andb_true_iff in HNP as [HA HB].
    pose (PP:=typ_product G A B A (quote A) a b PA (proj2 (quote_normal _ _ HA)) PB).
    pose proof (HGP _ PP) as Hab; cbn [maxRankLiteral] in HLP.
    assert (HGA : ContextLiterals (G & A) R) by (split; [exact HG|lia]).
    assert (HCGA : ContextGrades (G & A) R).
    { apply context_grades_extend with (a:=a); try assumption; lia. }
    cbn [typ_supported]; split; [exact Hab|]; repeat split.
    + apply IHF; try assumption; try (cbn [maxRankLiteral]; lia).
      exists (Nat.max (S a) b); split; [exact Hab|constructor; exact PP].
    + apply IHU; try assumption; try lia; exists a; split; [lia|constructor; exact PA].
    + apply IHUN; try assumption; try lia; exists a; split; [lia|constructor; exact PA].
    + apply IHA; try assumption; try (cbn [maxRankLiteral]; lia).
      apply sort_classified; exact (context_of_typ PA).
    + apply IHB; try assumption; try (cbn [maxRankLiteral]; lia).
      apply sort_classified; exact (context_of_typ PB).
    + apply IHC; try assumption; try (cbn [maxRankLiteral]; lia).
      apply sort_classified; exact (context_of_typ PC).
Qed.

End NormalizedGradeSupport.
Print Assumptions NormalizedGradeSupport.supported_mono.
Print Assumptions NormalizedGradeSupport.supported_literals.
Print Assumptions NormalizedGradeSupport.neutral_function.
Print Assumptions NormalizedGradeSupport.neutral_bounds.
Print Assumptions NormalizedGradeSupport.context_grades_inverse.
Print Assumptions NormalizedGradeSupport.normal_support.
