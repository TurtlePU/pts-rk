From Stdlib Require Import Lists.List.
From PTSrk Require Import Syntax Context Reduction DefEq Congruence AbstractRewriting.
From PTSrk.Combinatory Require Import Core ProductCatalogue IdentityCatalogue
  ConstantCatalogue SubstitutionCatalogue CatalogueHilbert HilbertAbstraction
  HilbertApplicative ContextualHilbert HilbertHeadReduction.

(** Typed finite neutral-body replay.  Every result keeps the actual input
    codes; no argument is reconstructed from a typing or reduction theorem. *)
Module HilbertNeutral.
Import HilbertApplicative HilbertAbstraction ContextualHilbert HilbertHeadReduction.

Fixpoint applications {n} (f : Code n) (xs : list (Code n)) : Code n :=
  match xs with
  | nil => f
  | List.cons x rest => applications (application f x) rest
  end.

Definition Strict {n} (M N : Term nat n) : Prop :=
  exists P, HeadBeta M P /\ RTC HeadBeta P N.

Lemma strict_native {n} (M N : Term nat n) :
  Strict M N -> exists P, M →ᵝ P /\ P ↠ᵝ N.
Proof.
  intros [P [hp hn]]. exists P. split.
  - apply head_beta_is_step. exact hp.
  - apply head_steps_reduction. exact hn.
Qed.

Lemma strict_forward {n} (M N : Term nat n) : Strict M N -> M ↠ᵝ N.
Proof.
  intro h. destruct (strict_native _ _ h) as [P [hp hn]].
  eapply rtc_step; eassumption.
Qed.

Theorem strict_target {n} (M N V : Term nat n) :
  Strict M N -> M ↠ᵝ V -> (forall f x, V <> app f x) -> N ↠ᵝ V.
Proof.
  intros [P [hp hn]] hv nonapp.
  eapply head_steps_postponement; [eapply rtc_step; eassumption | exact hv | exact nonapp].
Qed.

Corollary strict_product {n} (M N A : Term nat n) B :
  Strict M N -> M ↠ᵝ Π A B -> N ↠ᵝ Π A B.
Proof.
  intros h r. eapply strict_target; [exact h | exact r | intros; discriminate].
Qed.

Lemma strict_application {n} (M N x : Term nat n) :
  Strict M N -> Strict (app M x) (app N x).
Proof.
  intros [P [hp hn]]. exists (app P x). split.
  - apply head_app. exact hp.
  - exact (head_steps_apps (List.cons x nil) _ _ hn).
Qed.

Lemma applications_strict {n} (xs : list (Code n)) f g :
  Strict (expand f) (expand g) ->
  Strict (expand (applications f xs)) (expand (applications g xs)).
Proof.
  revert f g. induction xs; intros f g h; cbn; [exact h |].
  apply IHxs. apply strict_application. exact h.
Qed.

Lemma product_not_sort {n} (A : Term nat n) B r : ~ (Π A B =ᵝ 𝓤 r).
Proof.
  intro e. apply def_equiv_prop in e. destruct e as [U [hP hU]].
  rewrite (universe_reduct _ _ hU) in hP.
  destruct (rtc_Π_repr _ _ _ hP) as [? [? impossible]]. discriminate.
Qed.

Theorem product_body {n} {Gamma : Ctx nat n} {A B x : Code n} b :
  Convertible Gamma B (Π (expand A) (𝓤 b)) ->
  Convertible Gamma x (expand A) ->
  Convertible Gamma (application B x) (𝓤 b).
Proof.
  intros hB hx. exact (convertible_apply hB hx).
Qed.

Local Ltac normalize_data d :=
  unfold application_function_type, application_argument_type, binary_family_type in d;
  cbn in d; unfold subst, shift in d; cbn in d;
  autorewrite with syntax in d; cbn in d;
  repeat rewrite replace_renaming in d.

Theorem substitution_body {n} {Gamma : Ctx nat n} {A B C f g x : Code n} :
  Convertible Gamma f
    (application_function_type (expand A) (expand B) (expand C)) ->
  Convertible Gamma g (application_argument_type (expand A) (expand B)) ->
  Convertible Gamma x (expand A) ->
  Convertible Gamma (application (application f x) (application g x))
    (expand C $ expand x $ (expand g $ expand x)).
Proof.
  intros hf hg hx.
  pose proof (convertible_apply hf hx) as hfx. normalize_data hfx.
  pose proof (convertible_apply hg hx) as hgx. normalize_data hgx.
  pose proof (convertible_apply hfx hgx) as hr. normalize_data hr.
  exact hr.
Qed.

Theorem substitution_type_body {n} {Gamma : Ctx nat n} {A B C g x : Code n} c :
  Convertible Gamma C (binary_family_type (expand A) (expand B) c) ->
  Convertible Gamma g (application_argument_type (expand A) (expand B)) ->
  Convertible Gamma x (expand A) ->
  Convertible Gamma (application (application C x) (application g x)) (𝓤 c).
Proof.
  intros hC hg hx.
  pose proof (convertible_apply hC hx) as hCx. normalize_data hCx.
  pose proof (convertible_apply hg hx) as hgx. normalize_data hgx.
  pose proof (convertible_apply hCx hgx) as hr. normalize_data hr.
  exact hr.
Qed.

Local Ltac head_beta :=
  first [apply HilbertHeadReduction.head_beta | apply head_app; head_beta].
Local Ltac normalize :=
  cbn; unfold subst, shift; cbn; autorewrite with syntax.
Local Ltac compute_head :=
  eapply rtc_step; [head_beta | normalize].
Local Ltac strict_head :=
  unfold Strict; eexists; split; [head_beta | normalize].

Lemma i1_strict {n} a (A x : Code n) :
  Strict
    (expand (application (application
      (scheme (CatalogueHilbert.Identity (IdentityCatalogue.I1 a))) A) x))
    (expand x).
Proof.
  cbn [expand lift_closed CatalogueHilbert.subject IdentityCatalogue.subject Core.identity].
  strict_head. compute_head. reflexivity.
Qed.

Lemma i4_strict {n} a (A x : Code n) :
  Strict
    (expand (application (application
      (scheme (CatalogueHilbert.Identity (IdentityCatalogue.I4 a))) A) x))
    (expand A).
Proof.
  cbn [expand lift_closed CatalogueHilbert.subject IdentityCatalogue.subject].
  strict_head. compute_head. reflexivity.
Qed.

Lemma k1_strict {n} a b (A B x y : Code n) :
  Strict
    (expand (application (application (application (application
      (scheme (CatalogueHilbert.Constant (ConstantCatalogue.K1 a b))) A) B) x) y))
    (expand x).
Proof.
  cbn [expand lift_closed CatalogueHilbert.subject ConstantCatalogue.subject Core.constant_simple].
  strict_head. do 3 compute_head. reflexivity.
Qed.

Lemma k6_strict {n} a b (A B x y : Code n) :
  Strict
    (expand (application (application (application (application
      (scheme (CatalogueHilbert.Constant (ConstantCatalogue.K6 a b))) A) B) x) y))
    (expand A).
Proof.
  cbn [expand lift_closed CatalogueHilbert.subject ConstantCatalogue.subject].
  strict_head. do 3 compute_head. reflexivity.
Qed.

Lemma p6_strict {n} a b (A B x : Code n) :
  Strict
    (expand (application (application (application
      (scheme (CatalogueHilbert.Product (ProductCatalogue.P6 a b))) A) B) x))
    (expand (application B x)).
Proof.
  cbn [expand lift_closed CatalogueHilbert.subject ProductCatalogue.subject].
  strict_head. do 2 compute_head. reflexivity.
Qed.

Lemma s1_strict {n} a b c d (A B C f g x : Code n) :
  Strict
    (expand (application (application (application (application (application (application
      (scheme (CatalogueHilbert.Substitution
        (SubstitutionCatalogue.make SubstitutionCatalogue.S1 a b c d))) A) B) C) f) g) x))
    (expand (application (application f x) (application g x))).
Proof.
  cbn [expand lift_closed CatalogueHilbert.subject SubstitutionCatalogue.subject Core.substitution].
  strict_head. do 5 compute_head. reflexivity.
Qed.

Lemma s8_strict {n} a b c d (A B C f g x : Code n) :
  Strict
    (expand (application (application (application (application (application (application
      (scheme (CatalogueHilbert.Substitution
        (SubstitutionCatalogue.make SubstitutionCatalogue.S8 a b c d))) A) B) C) f) g) x))
    (expand (application (application C x) (application g x))).
Proof.
  cbn [expand lift_closed CatalogueHilbert.subject SubstitutionCatalogue.subject
    SubstitutionCatalogue.is_type_body SubstitutionCatalogue.exposure_count
    SubstitutionCatalogue.prefix6 SubstitutionCatalogue.prefix5 SubstitutionCatalogue.prefix4
    SubstitutionCatalogue.prefix3 SubstitutionCatalogue.prefix2 SubstitutionCatalogue.prefix1
    SubstitutionCatalogue.binder].
  strict_head. do 5 compute_head. reflexivity.
Qed.

Print Assumptions strict_forward.
Print Assumptions strict_native.
Print Assumptions strict_target.
Print Assumptions strict_product.
Print Assumptions product_body.
Print Assumptions substitution_body.
Print Assumptions substitution_type_body.
Print Assumptions i1_strict.
Print Assumptions i4_strict.
Print Assumptions k1_strict.
Print Assumptions k6_strict.
Print Assumptions p6_strict.
Print Assumptions s1_strict.
Print Assumptions s8_strict.
End HilbertNeutral.
