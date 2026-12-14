(** The literal PTSe rules of van Doorn--Geuvers--Wiedijk, Figure 3.1,
    specialized to the ORIGINAL rank PTS and de Bruijn syntax. Context,
    typing and equality derivations are independent finite data. In
    particular conversion has only its typing and typed-equality premises;
    formation of the new type is a conclusion of equality projection.

    The earlier PTSrkModel.TypedEquality projection supplies the proof
    pattern. We use explicit reflexivity and only the existing syntactic
    Morphisms library here, with no dependency on the set model. *)
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Typing Ranks DefEq Reduction
  Congruence AbstractRewriting Preservation Inversions.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy.

Module ExplicitJudgments.

Inductive wf : forall {n}, Ctx nat n -> Type :=
| wf_empty : wf ε
| wf_extend {n} (G : Ctx nat n) A a : typ G A (𝓤 a) -> wf (G & A)
with typ : forall {n}, Ctx nat n -> Term nat n -> Term nat n -> Type :=
| typ_sort {n} (G : Ctx nat n) i : wf G -> typ G (𝓤 i) (𝓤 0)
| typ_variable {n} (G : Ctx nat n) i : wf G -> typ G (var i) (G !! i)
| typ_product {n} (G : Ctx nat n) A B a b :
    typ G A (𝓤 a) -> typ (G & A) B (𝓤 b) ->
    typ G (Π A B) (𝓤 (Nat.max (S a) b))
| typ_lambda {n} (G : Ctx nat n) A B t a b :
    typ G A (𝓤 a) -> typ (G & A) B (𝓤 b) ->
    typ (G & A) t B -> typ G (lam A t) (Π A B)
| typ_application {n} (G : Ctx nat n) A B f u :
    typ G f (Π A B) -> typ G u A -> typ G (app f u) (B ◁ u)
| typ_conversion {n} (G : Ctx nat n) t A B a :
    typ G t A -> equal G A B (𝓤 a) -> typ G t B
with equal : forall {n}, Ctx nat n -> Term nat n -> Term nat n -> Term nat n -> Type :=
| equal_reflexive {n} (G : Ctx nat n) t A :
    typ G t A -> equal G t t A
| equal_symmetric {n} (G : Ctx nat n) t u A :
    equal G t u A -> equal G u t A
| equal_transitive {n} (G : Ctx nat n) t u v A :
    equal G t u A -> equal G u v A -> equal G t v A
| equal_beta {n} (G : Ctx nat n) A B t u a b :
    typ G A (𝓤 a) -> typ (G & A) B (𝓤 b) ->
    typ (G & A) t B -> typ G u A ->
    equal G (app (lam A t) u) (t ◁ u) (B ◁ u)
| equal_product {n} (G : Ctx nat n) A A' B B' a b :
    equal G A A' (𝓤 a) -> equal (G & A) B B' (𝓤 b) ->
    equal G (Π A B) (Π A' B') (𝓤 (Nat.max (S a) b))
| equal_lambda {n} (G : Ctx nat n) A A' B t t' a b :
    equal G A A' (𝓤 a) -> equal (G & A) t t' B ->
    typ (G & A) B (𝓤 b) -> equal G (lam A t) (lam A' t') (Π A B)
| equal_application {n} (G : Ctx nat n) A B f f' u u' :
    equal G f f' (Π A B) -> equal G u u' A ->
    equal G (app f u) (app f' u') (B ◁ u)
| equal_conversion {n} (G : Ctx nat n) t u A B a :
    equal G t u A -> equal G A B (𝓤 a) -> equal G t u B.

Scheme wf_induction := Induction for wf Sort Prop
with typ_induction := Induction for typ Sort Prop
with equal_induction := Induction for equal Sort Prop.
Combined Scheme certificate_induction from wf_induction, typ_induction, equal_induction.

Theorem equal_beta_conversion n (G : Ctx nat n) t u A :
  equal G t u A -> t =ᵝ u.
Proof.
  intro H; induction H.
  - reflexivity.
  - symmetry; assumption.
  - etransitivity; eassumption.
  - apply eq_in; constructor.
  - transitivity (Π A' B); cong_simple; assumption.
  - transitivity (lam A' t); cong_simple; assumption.
  - transitivity (app f' u); cong_simple; assumption.
  - assumption.
Qed.

(** Only syntactic context transport is needed for dependent congruence. *)
Lemma original_binder_transport n (G : Ctx nat n) A A' a t T :
  @Typing.typ nat RankSorts n G A (𝓤 a) -> A =ᵝ A' ->
  @Typing.typ nat RankSorts (S n) (G & A) t T ->
  @Typing.typ nat RankSorts (S n) (G & A') t T.
Proof.
  intros HA EA HT.
  pose proof (typing_replace _ _ _ HT (S n) (G & A') (@var nat (S n))) as H.
  rewrite !replace_var in H; apply H.
  intros i; rewrite replace_var; dependent elimination i as [fzero | fsucc j].
  - change (@Typing.typ nat RankSorts _ (G & A') (var fzero) (shift A)).
    eapply typ_conv with (T := shift A') (ℓ := a).
    + constructor.
    + change (@Typing.typ nat RankSorts _ (G & A') (shift A) (shift (𝓤 a))).
      apply weakening; exact HA.
    + apply rename_equiv; symmetry; exact EA.
  - exact (@typ_var nat RankSorts _ _ (fsucc j)).
Qed.

Definition original_context {n} (G : Ctx nat n) :=
  inhabited (@Preservation.wf nat RankSorts n G).

Theorem original_projection :
  (forall n (G : Ctx nat n), wf G -> original_context G) /\
  (forall n (G : Ctx nat n) t A, typ G t A ->
    @Typing.typ nat RankSorts n G t A /\ original_context G) /\
  (forall n (G : Ctx nat n) t u A, equal G t u A ->
    @Typing.typ nat RankSorts n G t A /\
    @Typing.typ nat RankSorts n G u A /\ original_context G).
Proof.
  apply certificate_induction.
  - constructor; apply Preservation.wf_empty.
  - intros n G A a H [HA [HG]]. constructor; eapply Preservation.wf_cons; eassumption.
  - intros n G i H HG. split; [constructor; reflexivity | exact HG].
  - intros n G i H HG. split; [constructor | exact HG].
  - intros n G A B a b H [HA HG] H' [HB HGA].
    split; [eapply typ_Π; try eassumption; reflexivity | exact HG].
  - intros n G A B t a b H [HA HG] H' [HB HGA] Ht [HT HGt].
    split; [eapply typ_λ; eassumption | exact HG].
  - intros n G A B f u H [HF HG] H' [HU HG'].
    split; [eapply typ_app; eassumption | exact HG].
  - intros n G t A B a Ht [HT HGt] HE [HA [HB HG]].
    split; [eapply typ_conv; [exact HT | exact HB | eapply equal_beta_conversion; exact HE] | exact HG].
  - intros n G t A H [HT HG]. auto.
  - intros n G t u A HE [HT [HU HG]]. auto.
  - intros n G t u v A HE [HT [HU HG]] HE' [HU' [HV HG']]. auto.
  - intros n G A B t u a b HA [TA HG] HB [TB HGA] HT [TT HGt] HU [TU HGu].
    split; [eapply typ_app; [eapply typ_λ; eassumption | exact TU] |]. split.
    + eapply substitution_lemma; eassumption.
    + exact HG.
  - intros n G A A' B B' a b HE [HA [HA' HG]] HE' [HB [HB' HGA]].
    assert (EA : A =ᵝ A') by (eapply equal_beta_conversion; exact HE).
    split; [eapply typ_Π; try eassumption; reflexivity |]. split.
    + eapply typ_Π; [exact HA' | exact (original_binder_transport n G A A' a B' (𝓤 b) HA EA HB') | reflexivity].
    + exact HG.
  - intros n G A A' B t t' a b HE [HA [HA' HG]] HE' [HT [HT' HGA]] HB [TB HGB].
    assert (EA : A =ᵝ A') by (eapply equal_beta_conversion; exact HE).
    split; [eapply typ_λ; eassumption |]. split.
    + eapply typ_conv with (T := Π A' B) (ℓ := Nat.max (S a) b).
      * eapply typ_λ; [exact HA' | exact (original_binder_transport n G A A' a t' B HA EA HT')].
      * eapply typ_Π; [exact HA | exact TB | reflexivity].
      * cong_simple; symmetry; exact EA.
    + exact HG.
  - intros n G A B f f' u u' HE [HF [HF' [HG]]] HE' [HU [HU' HGu]].
    assert (EU : u =ᵝ u') by (eapply equal_beta_conversion; exact HE').
    destruct (type_is_correct f (Π A B) HF HG) as [q TP].
    destruct (Π_inversion RankSorts A (𝓤 q) B TP)
      as [a [b [l [R [TA [TB ET]]]]]].
    split; [eapply typ_app; eassumption |]. split.
    + eapply typ_conv with (T := B ◁ u') (ℓ := b).
      * eapply typ_app; eassumption.
      * change (@Typing.typ nat RankSorts n G (B ◁ u) ((𝓤 b) ◁ u)).
        eapply substitution_lemma; eassumption.
      * apply equiv_sub; symmetry; exact EU.
    + constructor; exact HG.
  - intros n G t u A B a HE [HT [HU HG']] HE' [HA [HB HG]].
    assert (EA : A =ᵝ B) by (eapply equal_beta_conversion; exact HE').
    split; [eapply typ_conv; eassumption |]. split; [eapply typ_conv; eassumption | exact HG].
Qed.

Theorem typing_original n (G : Ctx nat n) t A :
  typ G t A -> @Typing.typ nat RankSorts n G t A.
Proof. intro H; exact (proj1 (proj1 (proj2 original_projection) n G t A H)). Qed.

Theorem equality_original n (G : Ctx nat n) t u A : equal G t u A ->
  @Typing.typ nat RankSorts n G t A /\ @Typing.typ nat RankSorts n G u A /\ t =ᵝ u.
Proof.
  intro H; destruct (proj2 (proj2 original_projection) n G t u A H) as [HT [HU HG]].
  split; [exact HT |]. split; [exact HU |]. eapply equal_beta_conversion; exact H.
Qed.

(** Existential external coverage only. This is NOT an erasure algorithm or
    a bound on the size of the generated six-rule certificate. *)
Theorem source_certificate_exists n (G : Ctx nat n) t A : typ G t A ->
  exists p : NativeProofCodes.NativeProofCodes.Certificate n,
    NativeProofCodes.NativeProofCodes.check G p = true /\
    NativeProofCodes.NativeProofCodes.matches p t A.
Proof. intro H; apply certificate_complete, typing_original; exact H. Qed.

End ExplicitJudgments.
Print Assumptions ExplicitJudgments.equal_beta_conversion.
Print Assumptions ExplicitJudgments.original_binder_transport.
Print Assumptions ExplicitJudgments.original_projection.
Print Assumptions ExplicitJudgments.typing_original.
Print Assumptions ExplicitJudgments.equality_original.
Print Assumptions ExplicitJudgments.source_certificate_exists.
