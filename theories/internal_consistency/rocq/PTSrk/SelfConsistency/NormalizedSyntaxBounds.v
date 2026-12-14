(** Syntax bounds for auxiliary normal-type judgments. Normalization does
    not increase literal ranks. Classifier grades depend on the RAW subject
    and context lookup grades, not on expanded auxiliary derivation mass.
    These theorems do not yet bound whole witness construction or give EA
    deduction data. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds Rank Literals SortBounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts NormalTypeSubstitutionReadback
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypeViews
  NormalizedTypeRenaming.

Module NormalizedSyntaxBounds.
Import RankEstimate
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeViews.NormalizedTypeViews
  NormalizedTypeRenaming.NormalizedTypeRenaming.

Lemma readback_literals n (t u : Term nat n) d :
  readN t d=Some u -> maxRankLiteral u<=maxRankLiteral t.
Proof. intro E; apply literal_reduction, (readback_reduces _ _ _ _ E). Qed.

Lemma context_literals_mono n (G : Ctx nat n) a b :
  ContextLiterals G a -> a<=b -> ContextLiterals G b.
Proof. induction G; cbn [ContextLiterals]; intros; intuition lia. Qed.

Theorem type_literals : forall n (G : Ctx nat n) t T, typ G t T ->
  forall d, ContextLiterals G d -> maxRankLiteral t<=d ->
  maxRankLiteral T<=d+nodes t.
Proof.
  assert (H : (forall n (G : Ctx nat n), wf G -> True) /\
    (forall n (G : Ctx nat n) t T, typ G t T ->
      forall d, ContextLiterals G d -> maxRankLiteral t<=d ->
      maxRankLiteral T<=d+nodes t)).
  { apply judgment_induction.
    - exact I.
    - intros; exact I.
    - intros; cbn [maxRankLiteral nodes]; lia.
    - intros n G i W _ d HG HL.
      pose proof (index_literal_bound G d HG i); cbn [nodes]; lia.
    - intros n G Ann B A da a b PA IHA HR PB IHB d HG HL.
      cbn [maxRankLiteral] in HL.
      pose proof (readback_literals _ _ _ _ HR) as HLA.
      pose proof (IHA d HG ltac:(lia)) as Ha.
      assert (HGA : ContextLiterals (G & A) d) by (split; [exact HG|lia]).
      pose proof (IHB d HGA ltac:(lia)) as Hb.
      cbn [maxRankLiteral nodes] in *; lia.
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB PT IHT d HG HL.
      cbn [maxRankLiteral] in HL.
      pose proof (readback_literals _ _ _ _ HR) as HLA.
      assert (HGA : ContextLiterals (G & A) d) by (split; [exact HG|lia]).
      pose proof (IHT d HGA ltac:(lia)) as HB.
      cbn [maxRankLiteral nodes] in *; lia.
    - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR EC
        d HG HL.
      cbn [maxRankLiteral] in HL.
      pose proof (IHF d HG ltac:(lia)) as HF.
      pose proof (readback_literals _ _ _ _ HR) as HU.
      pose proof (readback_literals _ _ _ _ EC) as HC.
      pose proof (literal_subst B U) as HS.
      cbn [maxRankLiteral nodes] in *; lia.
  }
  exact (proj2 H).
Qed.

Corollary sort_grade n (G : Ctx nat n) t a d :
  typ G t (𝓤 a) -> ContextLiterals G d -> maxRankLiteral t<=d -> a<=d+nodes t.
Proof. intros P HG HL; exact (type_literals _ _ _ _ P d HG HL). Qed.

Definition ContextGrades {n} (G : Ctx nat n) R :=
  forall i, exists a, a<=R /\ inhabited (typ G (G !! i) (𝓤 a)).

Lemma context_grades_empty R : ContextGrades ε R.
Proof. intros i; dependent elimination i. Qed.

Lemma context_grades_mono n (G : Ctx nat n) R S :
  ContextGrades G R -> R<=S -> ContextGrades G S.
Proof. intros H E i; destruct (H i) as [a [Ha PA]]; exists a; split; [lia|exact PA]. Qed.

Lemma context_grades_extend n (G : Ctx nat n) A a R :
  ContextGrades G R -> typ G A (𝓤 a) -> normalb A=true -> a<=R ->
  ContextGrades (G & A) R.
Proof.
  intros H PA HN Ha i; dependent elimination i as [fzero|fsucc i].
  - exists a; split; [exact Ha|constructor].
    exact (weakened _ _ _ _ PA _ _ PA HN).
  - destruct (H i) as [b [Hb [PB]]]; exists b; split; [exact Hb|constructor].
    exact (weakened _ _ _ _ PB _ _ PA HN).
Qed.

Theorem classifier_grade : forall n (G : Ctx nat n) t T, typ G t T ->
  forall R, ContextLiterals G R -> ContextGrades G R -> maxRankLiteral t<=R ->
  forall r, typ G T (𝓤 r) -> r<=R+nodes t.
Proof.
  assert (H : (forall n (G : Ctx nat n), wf G -> True) /\
    (forall n (G : Ctx nat n) t T, typ G t T ->
      forall R, ContextLiterals G R -> ContextGrades G R -> maxRankLiteral t<=R ->
      forall r, typ G T (𝓤 r) -> r<=R+nodes t)).
  { apply judgment_induction.
    - exact I.
    - intros; exact I.
    - intros n G i W _ R HG HCG HL r Q; dependent elimination Q; lia.
    - intros n G i W _ R HG HCG HL r Q.
      destruct (HCG i) as [a [Ha [PA]]].
      pose proof (grade_unique _ _ _ _ _ PA Q); lia.
    - intros n G Ann B A da a b PA IHA HR PB IHB R HG HCG HL r Q.
      dependent elimination Q; lia.
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB PT IHT
        R HG HCG HL r Q.
      cbn [maxRankLiteral] in HL.
      pose proof (readback_literals _ _ _ _ HR) as HLA.
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNA.
      pose proof (sort_grade _ _ _ _ _ PAnn HG ltac:(lia)) as Ha.
      assert (HG' : ContextLiterals (G & A) (R+nodes Ann)).
      { split; [eapply context_literals_mono; [exact HG|lia]|lia]. }
      assert (HCG' : ContextGrades (G & A) (R+nodes Ann)).
      { apply context_grades_extend with (a:=a); try assumption.
        eapply context_grades_mono; [exact HCG|lia]. }
      pose proof (IHT (R+nodes Ann) HG' HCG' ltac:(lia) b PB) as Hb.
      destruct (product_parts _ _ _ _ _ Q HNA) as [a' b' PA' PB' Er].
      pose proof (grade_unique _ _ _ _ _ PA PA') as EA.
      pose proof (grade_unique _ _ _ _ _ PB PB') as EB.
      cbn [nodes]; lia.
    - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR EC
        R HG HCG HL r Q.
      pose proof (type_normal _ _ _ _ PU) as HA.
      pose (PP := typ_product G A B A (quote A) a b PA
        (proj2 (quote_normal _ _ HA)) PB).
      cbn [maxRankLiteral] in HL.
      pose proof (IHF R HG HCG ltac:(lia) (Nat.max (S a) b) PP) as Hf.
      pose proof (grade_unique _ _ _ _ _ PC Q) as Er.
      pose proof (Nat.le_max_r (S a) b); cbn [nodes]; lia.
  }
  exact (proj2 H).
Qed.

Corollary application_grades n (G : Ctx nat n) f A B a b R :
  typ G f (Π A B) -> typ G A (𝓤 a) -> typ (G & A) B (𝓤 b) ->
  ContextLiterals G R -> ContextGrades G R -> maxRankLiteral f<=R ->
  Nat.max (S a) b<=R+nodes f.
Proof.
  intros PF PA PB HG HCG HL.
  pose proof (type_normal _ _ _ _ PF) as HP; apply andb_true_iff in HP as [HA HB].
  exact (classifier_grade _ _ _ _ PF R HG HCG HL _
    (typ_product G A B A (quote A) a b PA (proj2 (quote_normal _ _ HA)) PB)).
Qed.

End NormalizedSyntaxBounds.
Print Assumptions NormalizedSyntaxBounds.readback_literals.
Print Assumptions NormalizedSyntaxBounds.type_literals.
Print Assumptions NormalizedSyntaxBounds.sort_grade.
Print Assumptions NormalizedSyntaxBounds.context_grades_extend.
Print Assumptions NormalizedSyntaxBounds.classifier_grade.
Print Assumptions NormalizedSyntaxBounds.application_grades.
