(** All grades in an auxiliary derivation are bounded by raw syntax and
    context budgets. Stored normal-argument/type/classifier derivations are
    covered, even when those normal terms are larger than the raw subject. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds Rank Literals SortBounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationReadback NormalizationReadbackScripts
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypeReduction
  NormalTypeEnvironments NormalizedSyntaxBounds NormalizedGradeSupport.

Module NormalizedRawGradeSupport.
Import RankEstimate
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeStructure.NormalizedTypeStructure NormalizedTypeReduction.NormalizedTypeReduction
  NormalTypeEnvironments.NormalTypeEnvironments NormalizedSyntaxBounds.NormalizedSyntaxBounds
  NormalizedGradeSupport.NormalizedGradeSupport.

Lemma normal_sorted_support n (G : Ctx nat n) t a (P : typ G t (𝓤 a)) R :
  ContextLiterals G R -> ContextGrades G R -> maxRankLiteral t<=R -> a<=R ->
  normalb t=true -> typ_supported R P.
Proof.
  intros HG HCG HL Ha HN; apply (proj2 normal_support _ _ _ _ P R); try assumption.
  apply sort_classified; exact (context_of_typ P).
Qed.

Lemma enlarge_context n (G : Ctx nat n) R K :
  ContextLiterals G R -> ContextGrades G R -> R<=K ->
  ContextLiterals G K /\ ContextGrades G K.
Proof.
  intros HG HCG HK; split; [eapply context_literals_mono|eapply context_grades_mono]; eassumption.
Qed.

Theorem raw_support : forall n (G : Ctx nat n) t T (P : typ G t T) R,
  ContextLiterals G R -> ContextGrades G R -> maxRankLiteral t<=R ->
  typ_supported (R+nodes t) P.
Proof.
  assert (H : (forall n (G : Ctx nat n),wf G -> True) /\
    (forall n (G : Ctx nat n) t T (P : typ G t T) R,
      ContextLiterals G R -> ContextGrades G R -> maxRankLiteral t<=R ->
      typ_supported (R+nodes t) P)).
  { apply judgment_induction.
    - exact I.
    - intros; exact I.
    - intros n G i W IW R HG HCG HL; cbn [typ_supported nodes].
      split; [exact (Nat.le_trans _ _ _ HL (Nat.le_add_r R 1))|].
      eapply (proj1 supported_mono _ _ W R (R+1)); [lia|apply (proj1 normal_support _ _ W R); assumption].
    - intros n G i W IW R HG HCG HL; cbn [typ_supported nodes].
      eapply (proj1 supported_mono _ _ W R (R+1)); [lia|apply (proj1 normal_support _ _ W R); assumption].
    - intros n G Ann B A da a b PA IHA HR PB IHB R HG HCG HL.
      cbn [maxRankLiteral] in HL; cbn [typ_supported nodes].
      pose proof (readback_literals _ _ _ _ HR) as HLA.
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNA.
      pose proof (sort_grade _ _ _ _ _ PA HG ltac:(lia)) as Ha.
      assert (HGA0 : ContextLiterals (G & A) R) by (split; [exact HG|lia]).
      pose proof (sort_grade _ _ _ _ _ PB HGA0 ltac:(lia)) as Hb.
      destruct (readback_preserves _ _ _ _ _ _ PA HR) as [PAN].
      assert (HGA : ContextLiterals (G & A) (R+nodes Ann)).
      { eapply context_literals_mono; [exact HGA0|lia]. }
      assert (HCGA : ContextGrades (G & A) (R+nodes Ann)).
      { apply context_grades_extend with (a:=a); try assumption.
        eapply context_grades_mono; [exact HCG|lia]. }
      split; [lia|]; split.
      + eapply (proj2 supported_mono); [|apply (IHA R HG HCG); lia]; lia.
      + eapply (proj2 supported_mono); [|apply (IHB _ HGA HCGA); lia]; lia.
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB PT IHT R HG HCG HL.
      cbn [maxRankLiteral] in HL; cbn [typ_supported nodes].
      set (K:=R+(1+nodes Ann+nodes t)).
      pose proof (readback_literals _ _ _ _ HR) as HLA.
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNA.
      pose proof (sort_grade _ _ _ _ _ PAnn HG ltac:(lia)) as Ha.
      assert (HGA0 : ContextLiterals (G & A) R) by (split; [exact HG|lia]).
      assert (HGA : ContextLiterals (G & A) (R+nodes Ann)).
      { eapply context_literals_mono; [exact HGA0|lia]. }
      assert (HCGA : ContextGrades (G & A) (R+nodes Ann)).
      { apply context_grades_extend with (a:=a); try assumption.
        eapply context_grades_mono; [exact HCG|lia]. }
      pose proof (classifier_grade _ _ _ _ PT _ HGA HCGA ltac:(lia) b PB) as Hb.
      pose proof (type_literals _ _ _ _ PT R HGA0 ltac:(lia)) as HLB.
      destruct (enlarge_context _ _ _ K HG HCG ltac:(unfold K; lia)) as [HGK HCGK].
      destruct (enlarge_context _ _ _ K HGA HCGA ltac:(unfold K; lia)) as [HGAK HCGAK].
      assert (SPA : typ_supported K PA).
      { apply normal_sorted_support; try assumption; unfold K; lia. }
      assert (SPB : typ_supported K PB).
      { apply normal_sorted_support; try assumption; unfold K; lia. }
      change (Nat.max (S a) b<=K /\ typ_supported K PAnn /\ typ_supported K PA /\
        typ_supported K PB /\ typ_supported K PT).
      split; [unfold K; lia|]; split.
      + eapply (proj2 supported_mono); [|apply (IHAnn R HG HCG); lia]; unfold K; lia.
      + split; [exact SPA|]; split; [exact SPB|].
        eapply (proj2 supported_mono); [|apply (IHT _ HGA HCGA); lia]; unfold K; lia.
    - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR EC
        R HG HCG HL.
      cbn [maxRankLiteral] in HL; cbn [typ_supported nodes].
      set (K:=R+(1+nodes f+nodes u)).
      pose proof (application_grades _ _ _ _ _ _ _ _ PF PA PB HG HCG ltac:(lia)) as Hab.
      pose proof (type_literals _ _ _ _ PF R HG ltac:(lia)) as HLP.
      pose proof (readback_literals _ _ _ _ HR) as HLU.
      pose proof (readback_literals _ _ _ _ EC) as HLC.
      pose proof (literal_subst B U) as HLS.
      pose proof (type_normal _ _ _ _ PF) as HNP; apply andb_true_iff in HNP as [HA HB].
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNU.
      cbn [maxRankLiteral] in HLP.
      destruct (enlarge_context _ _ _ K HG HCG ltac:(unfold K; lia)) as [HGK HCGK].
      assert (HGAK : ContextLiterals (G & A) K) by (split; [exact HGK|unfold K; lia]).
      assert (HCGAK : ContextGrades (G & A) K).
      { apply context_grades_extend with (a:=a); try assumption; unfold K; lia. }
      assert (SPUN : typ_supported K PUN).
      { apply (proj2 normal_support _ _ _ _ PUN K); try assumption; try (unfold K; lia).
        exists a; split; [unfold K; lia|constructor; exact PA]. }
      assert (SPA : typ_supported K PA).
      { apply normal_sorted_support; try assumption; unfold K; lia. }
      assert (SPB : typ_supported K PB).
      { apply normal_sorted_support; try assumption; unfold K; lia. }
      assert (SPC : typ_supported K PC).
      { apply normal_sorted_support; try assumption; unfold K; lia. }
      change (Nat.max (S a) b<=K /\ typ_supported K PF /\ typ_supported K PU /\
        typ_supported K PUN /\ typ_supported K PA /\ typ_supported K PB /\ typ_supported K PC).
      split; [unfold K; lia|]; split.
      + eapply (proj2 supported_mono); [|apply (IHF R HG HCG); lia]; unfold K; lia.
      + split.
        * eapply (proj2 supported_mono); [|apply (IHU R HG HCG); lia]; unfold K; lia.
        * repeat split; assumption.
  }
  exact (proj2 H).
Qed.

End NormalizedRawGradeSupport.
Print Assumptions NormalizedRawGradeSupport.normal_sorted_support.
Print Assumptions NormalizedRawGradeSupport.raw_support.
