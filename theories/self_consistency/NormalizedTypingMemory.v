(** Retain the term fields of auxiliary typing data in the EXISTING external
    memory calculus. Erasure remains the original annotated subject. This
    supplies a joint bound on memory descendants, not yet a simulation of
    every auxiliary substitution or a bound in original source length. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Typing Preservation Ranks DefEq AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds Safety Morphisms.
From PTSrk.SelfConsistency Require Import PositiveNormalizationReadback
  NormalizedTypeJudgments NormalizedGradeSupport NormalizedNativeProfile
  NormalizedEnvironmentSafety PositiveNormalizationMemory
  PositiveNormalizationMemorySubstitution PositiveNormalizationMemoryTyping
  PositiveNormalizationMemoryReduction PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds.

Module NormalizedTypingMemory.
Import PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedGradeSupport.NormalizedGradeSupport
  NormalizedNativeProfile.NormalizedNativeProfile
  NormalizedEnvironmentSafety.NormalizedEnvironmentSafety
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemorySubstitution.PositiveNormalizationMemorySubstitution
  PositiveNormalizationMemoryTyping.PositiveNormalizationMemoryTyping
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence.PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds.

Fixpoint context_memory {n G} (W : @wf n G) : memory n :=
  match W with
  | wf_empty => MSort 0
  | wf_extend _ _ _ PA _ => Keep (MSort 0) (memory_shift (typing_memory PA))
  end
with typing_memory {n G t T} (P : @typ n G t T) : memory n :=
  match P with
  | typ_sort _ i W => Keep (Keep (MSort i) (context_memory W)) (MSort 0)
  | typ_variable G i W => Keep (Keep (MVar i) (context_memory W)) (embed (G !! i))
  | typ_product _ _ _ A _ a b PA _ PB =>
      Keep (MPi (typing_memory PA) (typing_memory PB))
        (Keep (MSort (Nat.max (S a) b)) (embed A))
  | typ_lambda _ _ _ _ _ _ _ _ PAnn _ PA PB _ Pt =>
      Keep (MLam (typing_memory PAnn) (typing_memory Pt))
        (MPi (typing_memory PA) (typing_memory PB))
  | typ_application _ _ _ _ _ _ _ _ _ _ _ Pf Pu PUN PA PB PC _ _ _ =>
      Keep (Keep (MApp (typing_memory Pf) (typing_memory Pu)) (typing_memory PUN))
        (Keep (typing_memory PC) (MPi (typing_memory PA) (typing_memory PB)))
  end.

Theorem memory_erasure :
  (forall n (G : Ctx nat n) (W : wf G),erase (context_memory W)=𝓤 0) /\
  (forall n (G : Ctx nat n) t T (P : typ G t T),erase (typing_memory P)=t).
Proof.
  apply judgment_induction; intros; cbn [context_memory typing_memory erase];
    congruence.
Qed.

Definition type_payload {n} (m : memory n) : memory n :=
  match m with Keep _ p=>p | _=>MSort 0 end.

Theorem type_payload_erasure n (G : Ctx nat n) t T (P : typ G t T) :
  erase (type_payload (typing_memory P))=T.
Proof.
  destruct P; cbn [typing_memory type_payload erase]; rewrite ?erase_embed,
    ?(proj2 memory_erasure); reflexivity.
Qed.

Lemma payload_nodes n (m : memory n) : memory_nodes (type_payload m)<=memory_nodes m.
Proof. destruct m; cbn [type_payload memory_nodes]; lia. Qed.

(** These maxima include every written subject/type and normal-domain field,
    and every context-declaration subtree. Weak script payloads are separate:
    they must be trimmed using their already proved readback bounds. *)
Fixpoint context_fields {n G} (W : @wf n G) : nat :=
  match W with wf_empty=>1 | wf_extend _ _ _ PA _=>typing_fields PA end
with typing_fields {n G t T} (P : @typ n G t T) : nat :=
  Nat.max (nodes t) (Nat.max (nodes T)
    (match P with
    | typ_sort _ _ W | typ_variable _ _ W=>context_fields W
    | typ_product _ _ _ A _ _ _ PA _ PB=>Nat.max (nodes A) (Nat.max (typing_fields PA) (typing_fields PB))
    | typ_lambda _ _ _ _ _ _ _ _ PAnn _ PA PB _ Pt=>
        Nat.max (typing_fields PAnn) (Nat.max (typing_fields PA) (Nat.max (typing_fields PB) (typing_fields Pt)))
    | typ_application _ _ _ _ _ _ _ _ _ _ _ Pf Pu PUN PA PB PC _ _ _=>
        Nat.max (typing_fields Pf) (Nat.max (typing_fields Pu) (Nat.max (typing_fields PUN)
          (Nat.max (typing_fields PA) (Nat.max (typing_fields PB) (typing_fields PC)))))
    end)).

Lemma typing_root_fields n (G : Ctx nat n) t T (P : typ G t T) :
  nodes t<=memory_nodes (typing_memory P) /\ nodes T<=memory_nodes (typing_memory P).
Proof.
  split.
  - pose proof (erase_nodes n (typing_memory P)) as H.
    rewrite (proj2 memory_erasure _ _ _ _ P) in H; exact H.
  - pose proof (erase_nodes n (type_payload (typing_memory P))) as H.
    rewrite (type_payload_erasure _ _ _ _ P) in H.
    eapply Nat.le_trans; [exact H|apply payload_nodes].
Qed.

Theorem fields_retained :
  (forall n (G : Ctx nat n) (W : wf G),context_fields W<=memory_nodes (context_memory W)) /\
  (forall n (G : Ctx nat n) t T (P : typ G t T),typing_fields P<=memory_nodes (typing_memory P)).
Proof.
  apply judgment_induction.
  - reflexivity.
  - intros n G A a PA IH HA; cbn [context_fields context_memory memory_nodes].
    unfold memory_shift; rewrite memory_rename_nodes; lia.
  - intros; cbn [typing_fields typing_memory nodes memory_nodes]; lia.
  - intros; cbn [typing_fields typing_memory nodes memory_nodes]; rewrite embed_nodes; lia.
  - intros n G Ann B A da a b PA IHA HR PB IHB.
    pose proof (typing_root_fields _ _ _ _ (typ_product G Ann B A da a b PA HR PB)) as [HT HU].
    cbn [typing_fields]; apply Nat.max_lub; [exact HT|]; apply Nat.max_lub; [exact HU|].
    cbn [typing_memory memory_nodes]; rewrite embed_nodes; lia.
  - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt.
    pose proof (typing_root_fields _ _ _ _ (typ_lambda G Ann t A B da a b PAnn HR PA PB HNB Pt)) as [HT HU].
    cbn [typing_fields]; apply Nat.max_lub; [exact HT|]; apply Nat.max_lub; [exact HU|].
    cbn [typing_memory memory_nodes]; lia.
  - intros n G f u A B C du U a b dc Pf IHf Pu IHu PUN IHUN PA IHA PB IHB PC IHC HNC HR EC.
    pose proof (typing_root_fields _ _ _ _ (typ_application G f u A B C du U a b dc
      Pf Pu PUN PA PB PC HNC HR EC)) as [HT HU].
    cbn [typing_fields]; apply Nat.max_lub; [exact HT|]; apply Nat.max_lub; [exact HU|].
    cbn [typing_memory memory_nodes]; lia.
Qed.

Lemma garbage_last_conversion n (G : Ctx nat n) A B a b (m : memory (S n)) T R :
  @Preservation.wf nat RankSorts n G ->
  @Typing.typ nat RankSorts n G A (𝓤 a) -> @Typing.typ nat RankSorts n G B (𝓤 b) ->
  def_equiv nat n A B -> @Typing.typ nat RankSorts (S n) (G & A) (erase m) T ->
  GarbageSafe (G & A) m R -> GarbageSafe (G & B) m R.
Proof.
  intros WG PA PB E PT HS; rewrite <-(memory_rename_id m).
  eapply (garbage_rename (S n) m (G & A) T (S n) (G & B) (fun i=>i) R);
    [eapply Preservation.wf_cons; eassumption|
    eapply Preservation.wf_cons; eassumption|exact PT|
    exact (last_conversion _ _ _ _ _ PA E)|exact HS].
Qed.

Lemma keep_safe n (G : Ctx nat n) m p R U :
  MemorySafe G m R -> MemorySafe G p R ->
  @Typing.typ nat RankSorts n G (erase p) U -> MemorySafe G (Keep m p) R.
Proof.
  intros [HM GM] [HP GP] PT; split; [exact HM|].
  cbn [GarbageSafe]; split; [exact GM|]; split; [exact GP|]; exists U; auto.
Qed.

Theorem memory_supported :
  (forall n (G : Ctx nat n) (W : wf G) R,
    wf_supported R W -> MemorySafe G (context_memory W) R) /\
  (forall n (G : Ctx nat n) t T (P : typ G t T) R,
    typ_supported R P -> MemorySafe G (typing_memory P) R).
Proof.
  apply judgment_induction.
  - intros R _; split; exact I.
  - intros n G A a PA IH HA R [Ha HP]; cbn [context_memory].
    destruct (context_original _ _ _ _ PA) as [WG].
    pose proof (typed_original _ _ _ _ PA) as NP.
    destruct (IH R HP) as [HS HG]; apply keep_safe with (U:=𝓤 a).
    + split; exact I.
    + split.
      * unfold memory_shift; rewrite erase_rename,(proj2 memory_erasure _ _ _ _ PA).
        apply normal_rank_safe,normal_rename; exact HA.
      * eapply garbage_shift; [exact WG|rewrite (proj2 memory_erasure); exact NP|exact NP|exact HG].
    + unfold memory_shift; rewrite erase_rename,(proj2 memory_erasure _ _ _ _ PA).
      change (@Typing.typ nat RankSorts (S n) (G & A) (shift A) (shift (𝓤 a))).
      apply Typing.weakening; exact NP.
  - intros n G i W IH R [Hi HW]; cbn [typing_memory].
    apply keep_safe with (U:=𝓤 0); [|split; exact I|constructor; reflexivity].
    apply keep_safe with (U:=𝓤 0); [split; exact I|apply IH,HW|].
    rewrite (proj1 memory_erasure); constructor; reflexivity.
  - intros n G i W IH R HW; cbn [typing_memory].
    destruct (proj1 original_typing _ _ W) as [WG].
    destruct (type_is_correct _ _ (@Typing.typ_var nat RankSorts n G i) WG) as [a PA].
    apply keep_safe with (U:=𝓤 a).
    + apply keep_safe with (U:=𝓤 0); [split; exact I|apply IH,HW|].
      rewrite (proj1 memory_erasure); constructor; reflexivity.
    + apply memory_safe_embed,normal_rank_safe; exact (proj1 judgment_normality _ _ W i).
    + rewrite erase_embed; exact PA.
  - intros n G Ann B A da a b PA IHA HR PB IHB R [Hab [HA HB]].
    destruct (IHA R HA) as [SA GA],(IHB R HB) as [SB GB].
    destruct (context_original _ _ _ _ PA) as [WG].
    pose proof (typed_original _ _ _ _ PA) as NPA.
    assert (NAN : @Typing.typ nat RankSorts n G A (𝓤 a)).
    { eapply subject_reduction'; [exact NPA|exact WG|
        exact (NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback.readback_reduces _ _ _ _ HR)]. }
    cbn [typing_memory]; apply keep_safe with (U:=𝓤 0).
    + split.
      * cbn [erase]; rewrite (proj2 memory_erasure _ _ _ _ PA),(proj2 memory_erasure _ _ _ _ PB).
        exact (supported_rank_safe _ _ _ _ (typ_product G Ann B A da a b PA HR PB) R (conj Hab (conj HA HB))).
      * cbn [GarbageSafe]; rewrite (proj2 memory_erasure _ _ _ _ PA); split; [exact GA|].
        eapply garbage_last_conversion; [exact WG|exact NAN|exact NPA| | |exact GB].
        -- symmetry; exact (readback_equiv _ _ _ _ HR).
        -- rewrite (proj2 memory_erasure _ _ _ _ PB); exact (typed_original _ _ _ _ PB).
    + apply keep_safe with (U:=𝓤 a); [split; exact I| |].
      * apply memory_safe_embed,normal_rank_safe.
        exact (proj1 (proj1 NormalizationReadbackScripts.NormalizationReadbackScripts.readback_formed _ _ _ _ HR)).
      * rewrite erase_embed; exact NAN.
    + constructor; reflexivity.
  - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt R
      [Hab [HAnn [HA [HB Ht]]]].
    destruct (IHAnn R HAnn) as [SAnn GAnn],(IHA R HA) as [SA GA],
      (IHB R HB) as [SB GB],(IHt R Ht) as [St Gt].
    destruct (context_original _ _ _ _ PA) as [WG].
    pose proof (typed_original _ _ _ _ PA) as NPA.
    pose proof (typed_original _ _ _ _ PAnn) as NPAnn.
    cbn [typing_memory]; apply keep_safe with (U:=𝓤 (Nat.max (S a) b)).
    + split.
      * cbn [erase]; rewrite (proj2 memory_erasure _ _ _ _ PAnn),(proj2 memory_erasure _ _ _ _ Pt).
        exact (supported_rank_safe _ _ _ _ (typ_lambda G Ann t A B da a b PAnn HR PA PB HNB Pt)
          R (conj Hab (conj HAnn (conj HA (conj HB Ht))))).
      * cbn [GarbageSafe]; rewrite (proj2 memory_erasure _ _ _ _ PAnn); split; [exact GAnn|].
        eapply garbage_last_conversion; [exact WG|exact NPA|exact NPAnn| | |exact Gt].
        -- symmetry; exact (readback_equiv _ _ _ _ HR).
        -- rewrite (proj2 memory_erasure _ _ _ _ Pt); exact (typed_original _ _ _ _ Pt).
    + split.
      * cbn [erase RankSafe]; rewrite (proj2 memory_erasure _ _ _ _ PA),(proj2 memory_erasure _ _ _ _ PB).
        split; [rewrite (proj2 memory_erasure _ _ _ _ PA) in SA; exact SA|
          rewrite (proj2 memory_erasure _ _ _ _ PB) in SB; exact SB].
      * cbn [GarbageSafe]; rewrite (proj2 memory_erasure _ _ _ _ PA); auto.
    + cbn [erase]; rewrite (proj2 memory_erasure _ _ _ _ PA),(proj2 memory_erasure _ _ _ _ PB).
      eapply Typing.typ_Π; [exact NPA|exact (typed_original _ _ _ _ PB)|reflexivity].
  - intros n G f u A B C du U a b dc Pf IHf Pu IHu PUN IHUN PA IHA PB IHB PC IHC HNC HR EC R
      [Hab [Hf [Hu [HUN [HA [HB HC]]]]]].
    destruct (IHf R Hf) as [Sf Gf],(IHu R Hu) as [Su Gu],(IHUN R HUN) as [SUN GUN],
      (IHA R HA) as [SA GA],(IHB R HB) as [SB GB],(IHC R HC) as [SC GC].
    cbn [typing_memory]; apply keep_safe with (U:=𝓤 b).
    + apply keep_safe with (U:=A).
      * split; [|cbn [GarbageSafe]; auto].
        cbn [erase]; rewrite (proj2 memory_erasure _ _ _ _ Pf),(proj2 memory_erasure _ _ _ _ Pu).
        exact (supported_rank_safe _ _ _ _ (typ_application G f u A B C du U a b dc
          Pf Pu PUN PA PB PC HNC HR EC) R (conj Hab (conj Hf (conj Hu (conj HUN (conj HA (conj HB HC))))))).
      * split; assumption.
      * rewrite (proj2 memory_erasure _ _ _ _ PUN); exact (typed_original _ _ _ _ PUN).
    + apply keep_safe with (U:=𝓤 (Nat.max (S a) b)); [split; assumption| |].
      * split.
        -- cbn [erase RankSafe]; rewrite (proj2 memory_erasure _ _ _ _ PA),(proj2 memory_erasure _ _ _ _ PB).
           split; [rewrite (proj2 memory_erasure _ _ _ _ PA) in SA; exact SA|
             rewrite (proj2 memory_erasure _ _ _ _ PB) in SB; exact SB].
        -- cbn [GarbageSafe]; rewrite (proj2 memory_erasure _ _ _ _ PA); auto.
      * cbn [erase]; rewrite (proj2 memory_erasure _ _ _ _ PA),(proj2 memory_erasure _ _ _ _ PB).
        eapply Typing.typ_Π; [exact (typed_original _ _ _ _ PA)|exact (typed_original _ _ _ _ PB)|reflexivity].
    + cbn [erase]; rewrite (proj2 memory_erasure _ _ _ _ PC); exact (typed_original _ _ _ _ PC).
Qed.

Corollary typing_memory_normal n (G : Ctx nat n) t T (P : typ G t T) R :
  typ_supported R P -> memory_normal (memory_rounds (S R) (typing_memory P))=true.
Proof.
  intro H; destruct (context_original _ _ _ _ P) as [WG].
  eapply rank_safe_memory_normal; [exact WG|rewrite (proj2 memory_erasure); exact (typed_original _ _ _ _ P)|].
  exact (proj2 memory_supported _ _ _ _ P R H).
Qed.

Theorem typing_memory_descendant n (G : Ctx nat n) t T (P : typ G t T) R m :
  typ_supported R P -> memory_reduces n (typing_memory P) m ->
  memory_nodes m<=tower (S R) (2*memory_nodes (typing_memory P)+2).
Proof.
  intros HP HM; eapply Nat.le_trans.
  - exact (normal_form_bounds_reduct n (typing_memory P)
      (memory_rounds (S R) (typing_memory P)) m (memory_rounds_reduces _ _ _)
      (typing_memory_normal _ _ _ _ P R HP) HM).
  - apply memory_rounds_nodes.
Qed.

End NormalizedTypingMemory.
Print Assumptions NormalizedTypingMemory.memory_erasure.
Print Assumptions NormalizedTypingMemory.type_payload_erasure.
Print Assumptions NormalizedTypingMemory.payload_nodes.
Print Assumptions NormalizedTypingMemory.typing_root_fields.
Print Assumptions NormalizedTypingMemory.fields_retained.
Print Assumptions NormalizedTypingMemory.garbage_last_conversion.
Print Assumptions NormalizedTypingMemory.keep_safe.
Print Assumptions NormalizedTypingMemory.memory_supported.
Print Assumptions NormalizedTypingMemory.typing_memory_normal.
Print Assumptions NormalizedTypingMemory.typing_memory_descendant.
