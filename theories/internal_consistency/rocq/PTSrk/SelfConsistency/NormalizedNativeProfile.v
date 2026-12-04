(** Native comparison with the ORIGINAL PTS and its independent quantitative
    memory argument. Auxiliary grade support yields a rank parameter, rather
    than using the size of an expanded context/typing tree as tower height.
    This is an external bound; native comparison is not an EA deduction. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Typing Preservation Ranks DefEq Reduction Congruence AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds RedexRanks Morphisms Safety.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates PositiveNormalizationReadback
  NormalTypeSubstitutionReadback NormalizedTypeJudgments NormalizedTypeStructure
  NormalizedGradeSupport PositiveNormalizationReductionProfile
  PositiveNormalizationCertificateHeight PositiveNormalizationMemory
  PositiveNormalizationMemoryTyping PositiveNormalizationMemorySafety PositiveNormalizationMemoryBounds.
From PTSrk.SelfConsistency Require Import NormalizedMemoryDescent.

Module NormalizedNativeProfile.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeStructure.NormalizedTypeStructure NormalizedGradeSupport.NormalizedGradeSupport
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  PositiveNormalizationCertificateHeight.PositiveNormalizationCertificateHeight
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryTyping.PositiveNormalizationMemoryTyping
  PositiveNormalizationMemorySafety.PositiveNormalizationMemorySafety
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds.

Lemma readback_equiv n (t u : Term nat n) d : readN t d=Some u -> def_equiv nat n t u.
Proof. intro E; apply SortBounds.rtc_to_equiv,(readback_reduces _ _ _ _ E). Qed.

Lemma last_conversion n (G : Ctx nat n) A B a :
  @Typing.typ nat RankSorts n G A (𝓤 a) -> def_equiv nat n A B ->
  TypedRen (G & A) (G & B) (fun i=>i).
Proof.
  intros PA E i; rewrite replace_var; dependent elimination i as [fzero|fsucc i].
  - eapply Typing.typ_conv with (T:=shift B) (ℓ:=a).
    + constructor.
    + change (@Typing.typ nat RankSorts _ (G & B) (shift A) (shift (𝓤 a))).
      apply Typing.weakening; exact PA.
    + unfold shift; apply rename_equiv; symmetry; exact E.
  - change (@Typing.typ nat RankSorts _ (G & B) (var (fsucc i)) (shift (G !! i))).
    exact (@Typing.typ_var nat RankSorts _ (G & B) (fsucc i)).
Qed.

Lemma typing_last_conversion n (G : Ctx nat n) A B a t T :
  @Typing.typ nat RankSorts n G A (𝓤 a) -> def_equiv nat n A B ->
  @Typing.typ nat RankSorts (S n) (G & A) t T ->
  @Typing.typ nat RankSorts (S n) (G & B) t T.
Proof.
  intros PA E PT.
  pose proof (typing_rename (G & A) (G & B) (fun i=>i) t T
    (last_conversion _ _ _ _ _ PA E) PT) as H.
  now rewrite !rename_id in H.
Qed.

Theorem original_typing :
  (forall n (G : Ctx nat n),wf G -> inhabited (@Preservation.wf nat RankSorts n G)) /\
  (forall n (G : Ctx nat n) t T,typ G t T ->
    inhabited (@Preservation.wf nat RankSorts n G) /\ @Typing.typ nat RankSorts n G t T).
Proof.
  apply judgment_induction.
  - constructor; constructor.
  - intros n G A a PA [[HG] IHA] HN; constructor; eapply Preservation.wf_cons; eassumption.
  - intros n G i W HG; split; [exact HG|constructor; reflexivity].
  - intros n G i W HG; split; [exact HG|constructor].
  - intros n G Ann B A da a b PA [[HG] IHA] HR PB [[HGA] IHB].
    split; [constructor; exact HG|].
    assert (PAN : @Typing.typ nat RankSorts n G A (𝓤 a)).
    { eapply subject_reduction'; [exact IHA|exact HG|apply (readback_reduces _ _ _ _ HR)]. }
    eapply Typing.typ_Π; [exact IHA| |reflexivity].
    eapply typing_last_conversion; [exact PAN|symmetry; apply (readback_equiv _ _ _ _ HR)|exact IHB].
  - intros n G Ann t A B da a b PAnn [[HG] IHAnn] HR PA [_ IHA] PB [[HGA] IHB] HNB PT [_ IHT].
    split; [constructor; exact HG|].
    assert (PT' : @Typing.typ nat RankSorts (S n) (G & Ann) t B).
    { eapply typing_last_conversion; [exact IHA|symmetry; apply (readback_equiv _ _ _ _ HR)|exact IHT]. }
    eapply Typing.typ_conv with (T:=Π Ann B) (ℓ:=Nat.max (S a) b).
    + eapply Typing.typ_λ; eassumption.
    + eapply Typing.typ_Π; [exact IHA|exact IHB|reflexivity].
    + apply Π_cong_l; apply (readback_equiv _ _ _ _ HR).
  - intros n G f u A B C du U a b dc PF [[HG] IHF] PU [_ IHU] PUN [_ IHUN]
      PA [_ IHA] PB [_ IHB] PC [_ IHC] HNC HR EC.
    split; [constructor; exact HG|].
    eapply Typing.typ_conv with (T:=subst B u) (ℓ:=b).
    + eapply Typing.typ_app; eassumption.
    + exact IHC.
    + transitivity (subst B U).
      * apply equiv_sub,(readback_equiv _ _ _ _ HR).
      * apply (readback_equiv _ _ _ _ EC).
Qed.

Corollary typed_original n (G : Ctx nat n) t T : typ G t T ->
  @Typing.typ nat RankSorts n G t T.
Proof. intro P; exact (proj2 (proj2 original_typing _ _ _ _ P)). Qed.

Corollary context_original n (G : Ctx nat n) t T : typ G t T ->
  inhabited (@Preservation.wf nat RankSorts n G).
Proof. intro P; exact (proj1 (proj2 original_typing _ _ _ _ P)). Qed.

Lemma safe_last_conversion n (G : Ctx nat n) A B a b t T R :
  @Preservation.wf nat RankSorts n G ->
  @Typing.typ nat RankSorts n G A (𝓤 a) -> @Typing.typ nat RankSorts n G B (𝓤 b) ->
  def_equiv nat n A B -> @Typing.typ nat RankSorts (S n) (G & A) t T ->
  RankSafe (G & A) t R -> RankSafe (G & B) t R.
Proof.
  intros HG PA PB E PT HS.
  assert (HGA : @Preservation.wf nat RankSorts (S n) (G & A)) by (eapply Preservation.wf_cons; eassumption).
  assert (HGB : @Preservation.wf nat RankSorts (S n) (G & B)) by (eapply Preservation.wf_cons; eassumption).
  pose proof (safe_rename t (G & A) T (S n) (G & B) (fun i=>i) R HGA HGB PT
    (last_conversion _ _ _ _ _ PA E) HS) as H.
  now rewrite rename_id in H.
Qed.

Theorem supported_rank_safe : forall n (G : Ctx nat n) t T (P : typ G t T) R,
  typ_supported R P -> RankSafe G t R.
Proof.
  assert (H : (forall n (G : Ctx nat n),wf G -> True) /\
    (forall n (G : Ctx nat n) t T (P : typ G t T) R,typ_supported R P -> RankSafe G t R)).
  { apply judgment_induction.
    - exact I.
    - intros; exact I.
    - intros; exact I.
    - intros; exact I.
    - intros n G Ann B A da a b PA IHA HR PB IHB R [Hab [HPA HPB]].
      split; [apply IHA,HPA|].
      destruct (context_original _ _ _ _ PA) as [HG].
      pose proof (typed_original _ _ _ _ PA) as NPA.
      assert (NPAN : @Typing.typ nat RankSorts n G A (𝓤 a)).
      { eapply subject_reduction'; [exact NPA|exact HG|apply (readback_reduces _ _ _ _ HR)]. }
      eapply safe_last_conversion; [exact HG|exact NPAN|exact NPA| |exact (typed_original _ _ _ _ PB)|apply IHB,HPB].
      symmetry; apply (readback_equiv _ _ _ _ HR).
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB PT IHT R
        [Hab [HPAnn [HPA [HPB HPT]]]].
      split; [apply IHAnn,HPAnn|].
      destruct (context_original _ _ _ _ PA) as [HG].
      eapply safe_last_conversion; [exact HG|exact (typed_original _ _ _ _ PA)|
        exact (typed_original _ _ _ _ PAnn)| |exact (typed_original _ _ _ _ PT)|apply IHT,HPT].
      symmetry; apply (readback_equiv _ _ _ _ HR).
    - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR EC R
        [Hab [HPF [HPU [HPUN [HPA [HPB HPC]]]]]].
      split; [apply IHF,HPF|]; split; [apply IHU,HPU|].
      intros HL r Hr; destruct (context_original _ _ _ _ PF) as [HG].
      assert (HF : TypeRank G f (Nat.max (S a) b)).
      { exists (Π A B); split; [exact (typed_original _ _ _ _ PF)|].
        eapply Typing.typ_Π; [exact (typed_original _ _ _ _ PA)|exact (typed_original _ _ _ _ PB)|reflexivity]. }
      assert (E : r=Nat.max (S a) b) by (eapply type_rank_unique; eassumption); lia.
  }
  exact (proj2 H).
Qed.

Lemma rank_safe_memory_normal n d (t : memory n) : forall G T,
  @Preservation.wf nat RankSorts n G -> @Typing.typ nat RankSorts n G (erase t) T ->
  MemorySafe G t d -> memory_normal (memory_rounds (S d) t)=true.
Proof.
  revert t; induction d; intros t G T HG HT HS; cbn [memory_rounds].
  - eapply zero_safe_cleanup; eassumption.
  - change (memory_normal (memory_rounds (S d) (memory_pass t))=true).
    eapply IHd; [exact HG|apply pass_erasure_typed; eassumption|eapply memory_pass_safe; eassumption].
Qed.

Theorem supported_profile n (G : Ctx nat n) t T (P : typ G t T) R :
  typ_supported R P ->
  Profile t (tower (S R) (2*nodes t+2)) (tower (S R) (2*nodes t+2)).
Proof.
  exact (NormalizedMemoryDescent.NormalizedMemoryDescent.supported_profile n G t T P R).
Qed.

Corollary supported_certificate_bound n (G : Ctx nat n) t T (P : typ G t T) R d :
  typ_supported R P -> checkN t d=true ->
  let H:=tower (S R) (2*nodes t+2) in
  PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds.normal_size d<=
    8^(3*(S H*S H+H)+2).
Proof.
  intros HP HC H; apply accepted_normal_profile_bound with (t:=t); [exact HC|].
  exact (supported_profile _ _ _ _ P R HP).
Qed.

End NormalizedNativeProfile.
Print Assumptions NormalizedNativeProfile.original_typing.
Print Assumptions NormalizedNativeProfile.typed_original.
Print Assumptions NormalizedNativeProfile.supported_rank_safe.
Print Assumptions NormalizedNativeProfile.supported_profile.
Print Assumptions NormalizedNativeProfile.supported_certificate_bound.
