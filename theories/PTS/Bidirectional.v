From Equations Require Import Equations.
From Stdlib.Relations Require Import Relations.
From PTSrk.PTS Require Import Preservation SN.

Inductive BTerm (L: Type) (n: nat): Type :=
  | 𝓤ᵇ: L -> BTerm L n
  | Πᵇ: BTerm L n -> BTerm L (S n) -> BTerm L n
  | varᵇ: Fin n -> BTerm L n
  | lamAnn: BTerm L n -> BTerm L (S n) -> BTerm L n
  | lamᵇ: BTerm L (S n) -> BTerm L n
  | appᵇ: BTerm L n -> BTerm L n -> BTerm L n
  | ascr: BTerm L n -> BTerm L n -> BTerm L n.
Arguments 𝓤ᵇ [_ _] _.
Arguments Πᵇ [_ _] _ _.
Arguments varᵇ [_ _] _.
Arguments lamAnn [_ _] _ _.
Arguments lamᵇ [_ _] _.
Arguments appᵇ [_ _] _ _.
Arguments ascr [_ _] _ _.
Notation "[ T ]ᵇ t" := (lamAnn T t) (at level 30).
Infix "$ᵇ" := appᵇ (at level 40, left associativity).

Reserved Notation "Γ ⊢ t → t' ∈ T" (at level 60).
Reserved Notation "Γ ⊢ T ∋ t → t'" (at level 60).
Inductive check {L} `{Sort_sig L} {n} (Γ: Ctx L n):
  Term L n -> BTerm L n -> Term L n -> Prop :=
  | check_lam t t' U T:
      Γ & U ⊢ T ∋ t → t' ->
      Γ ⊢ Π U T ∋ lamᵇ t → [U] t'
  | check_step t t' T T':
      T →ᵝ T' -> Γ ⊢ T' ∋ t → t' ->
      Γ ⊢ T ∋ t → t'
  | check_conv t t' T T':
      Γ ⊢ t → t' ∈ T' -> T =ᵝ T' ->
      Γ ⊢ T ∋ t → t'
where "Γ ⊢ T ∋ t → t'" := (check Γ T t t')
with synth {L} `{Sort_sig L} {n} (Γ: Ctx L n):
  BTerm L n -> Term L n -> Term L n -> Prop :=
  | synth_𝓤 ℓ ℓ': axiom ℓ ℓ' -> Γ ⊢ 𝓤ᵇ ℓ → 𝓤 ℓ ∈ 𝓤 ℓ'
  | synth_Π T T' U U' ℓᵀ ℓᵁ ℓ: rule ℓᵀ ℓᵁ ℓ ->
      Γ ⊢ T → T' ∈ 𝓤 ℓᵀ -> Γ & T' ⊢ U → U' ∈ 𝓤 ℓᵁ ->
      Γ ⊢ Πᵇ T U → Π T' U' ∈ 𝓤 ℓ
  | synth_lamAnn U U' ℓ T t t':
      Γ ⊢ U → U' ∈ 𝓤 ℓ -> Γ & U' ⊢ t → t' ∈ T ->
      Γ ⊢ [U]ᵇ t → [U'] t' ∈ Π U' T
  | synth_var i: Γ ⊢ varᵇ i → var i ∈ Γ !! i
  | synth_app U T t t' u u':
      Γ ⊢ t → t' ∈ Π U T -> Γ ⊢ U ∋ u → u' ->
      Γ ⊢ t $ᵇ u → t' $ u' ∈ T ◁ u'
  | synth_step t t' T T':
      Γ ⊢ t → t' ∈ T -> T →ᵝ T' ->
      Γ ⊢ t → t' ∈ T'
  | synth_ascr t t' T T' ℓ:
      Γ ⊢ T → T' ∈ 𝓤 ℓ -> Γ ⊢ T' ∋ t → t' ->
      Γ ⊢ ascr t T → t' ∈ T'
where "Γ ⊢ t → t' ∈ T" := (synth Γ t t' T).

Scheme check_synth := Minimality for check Sort Prop
with synth_check := Minimality for synth Sort Prop.

Combined Scheme bidir from check_synth, synth_check.

Theorem bidir_sound {L} `{Sort_total_sig L} {n Γ}
  (T t: Term L n) tᵇ:
  (Γ ⊢ tᵇ → t ∈ T -> wf Γ -> Γ ⊢ t ⇐ T) /\
  (Γ ⊢ T ∋ tᵇ → t -> wf Γ -> forall ℓ,
    Γ ⊢ T ⇐ 𝓤 ℓ -> Γ ⊢ t ⇐ T).
Proof.
  enough (HEND: forall n (Γ: Ctx L n),
    (forall T tᵇ t, Γ ⊢ T ∋ tᵇ → t -> wf Γ ->
      forall ℓ, Γ ⊢ T ⇐ 𝓤 ℓ -> Γ ⊢ t ⇐ T) /\
    (forall tᵇ t T, Γ ⊢ tᵇ → t ∈ T -> wf Γ ->
      Γ ⊢ t ⇐ T)).
  { Set Firstorder Depth 6. firstorder. }
  apply bidir; clear dependent n; intros; intuition;
  try solve [simp_typ; eauto using wf]; eauto.
  - typ_inversion H3. simp_typ; eauto using wf.
  - apply typ_conv with (ℓ := ℓ) (T := T'); auto.
    + apply H5 with (ℓ := ℓ),
      subject_reduction with (t := T); auto.
    + symmetry. apply rtc_eq, rtc_in. auto.
  - apply typ_conv with (ℓ := ℓ) (T := T');
    auto using eq_sym.
  - pose proof H5. apply type_is_correct in H5; auto.
    destruct H5 as [ℓ]. typ_inversion H5.
    simp_typ; eauto.
  - pose proof H4. apply type_is_correct in H4; auto.
    destruct H4 as [ℓ].
    apply typ_conv with (T := T) (ℓ := ℓ); auto.
    + apply subject_reduction with (t := T); auto.
    + apply rtc_eq, rtc_in. auto.
Qed.
