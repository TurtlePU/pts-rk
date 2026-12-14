From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction DefEq Congruence AbstractRewriting.
From PTSrk.Combinatory Require Import ContextualHilbert ProductExposure HilbertHeadReduction
  CatalogueShapes CatalogueHilbert ProductCatalogue IdentityCatalogue ConstantCatalogue
  SubstitutionCatalogue.

(** Typed replay of a product-producing canonical axiom prefix.

    The spine records actual H+ argument proofs, allowing convertible
    argument types, and contracts only the displayed lambda prefix.  Its
    terminal product and exposed lambda have exactly the same annotation.
    Recovering such a spine from an arbitrary H+ proof, after shortening
    saturated neutral heads, remains a separate obligation. *)
Module HilbertGeneration.
Import ContextualHilbert ProductExposure HilbertHeadReduction.

(** Variable- and universe-headed applications cannot acquire a product
    head.  No typing or normalization premise is needed for this fact. *)
Inductive Rigid {n} : Term nat n -> Prop :=
| rigid_variable i : Rigid (var i)
| rigid_universe r : Rigid (𝓤 r)
| rigid_application f x : Rigid f -> Rigid (app f x).

Lemma rigid_step {n} (M N : Term nat n) : Rigid M -> M →ᵝ N -> Rigid N.
Proof.
  intro H. revert N. induction H; intros N HR; dependent elimination HR.
  - constructor. apply IHRigid. assumption.
  - constructor. assumption.
  - inversion H.
Qed.

Lemma rigid_reduct {n} (M N : Term nat n) : M ↠ᵝ N -> Rigid M -> Rigid N.
Proof. intro H. induction H; intro HM; [exact HM | apply IHRTC; eapply rigid_step; eassumption]. Qed.

Lemma rigid_apps {n} (xs : list (Term nat n)) M : Rigid M -> Rigid (apps M xs).
Proof. revert M. induction xs; intros M H; cbn; [exact H | apply IHxs; constructor; exact H]. Qed.

Theorem rigid_spine_not_product {n} (xs : list (Term nat n)) M A B :
  Rigid M -> ~ apps M xs ↠ᵝ Π A B.
Proof.
  intros HM HR. pose proof (rigid_reduct _ _ HR (rigid_apps _ _ HM)) as H.
  inversion H.
Qed.

Inductive SortTail : forall {n}, Term nat n -> Prop :=
| sort_tail {n} r : @SortTail n (𝓤 r)
| lambda_tail {n} (A : Term nat n) M : SortTail M -> SortTail (lam A M).

Lemma sort_tail_replace {n} (M : Term nat n) : SortTail M ->
  forall m (sigma : Fin n -> Term nat m), SortTail (replace sigma M).
Proof. intro H. induction H; intros; cbn; constructor; auto. Qed.

Lemma lambda_reduct {n} (A : Term nat n) M T :
  lam A M ↠ᵝ T -> exists A' M', T = lam A' M'.
Proof.
  intro H. depind H.
  - eauto.
  - inversion H; subst; eapply IHRTC; reflexivity.
Qed.

Theorem sort_tail_spine_not_product {n} (xs : list (Term nat n)) M A B :
  SortTail M -> ~ apps M xs ↠ᵝ Π A B.
Proof.
  revert M. induction xs; intros M HM HR; dependent elimination HM; cbn in HR.
  - inversion HR; subst; inversion H.
  - destruct (lambda_reduct _ _ _ HR) as [? [? H]]. discriminate.
  - eapply rigid_spine_not_product; [apply rigid_application, rigid_universe | exact HR].
  - eapply (IHxs (subst M0 a)).
    + apply sort_tail_replace. exact s.
    + eapply head_beta_spine_product. exact HR.
Qed.

Theorem catalogue_unexposed_sort l :
  CatalogueHilbert.exposure l = None ->
  CatalogueShapes.neutral_tail (CatalogueHilbert.subject l) = None ->
  SortTail (CatalogueHilbert.subject l).
Proof.
  destruct l as [s|s|s|s];
    [destruct s | destruct s | destruct s | destruct s as [p a b c d]; destruct p];
    cbn; intros; try discriminate; repeat constructor.
Qed.

Inductive ProductSpine {n} (Γ : Ctx nat n) :
  Term nat n -> Term nat n -> Term nat n -> Term nat n ->
  list (Term nat n) -> Term nat n -> Term nat (S n) -> nat -> Prop :=
| product_done A B a b :
    ProductSpine Γ (Π A B) (𝓤 a) (lam A B) (Π A (𝓤 b)) nil A B b
| product_argument A M T N U x X xs C D b :
    Derives Γ x X -> A =ᵝ X ->
    ProductSpine Γ (subst M x) (subst T x) (subst N x) (subst U x)
      xs C D b ->
    ProductSpine Γ (lam A M) (Π A T) (lam A N) (Π A U)
      (List.cons x xs) C D b.

(** The major type may reduce before every application and at the end.
    These are the remaining type changes after conversion stripping. *)
Inductive Arguments {n} (Γ : Ctx nat n) :
  Term nat n -> list (Term nat n) -> Term nat n -> Prop :=
| arguments_done T U : T ↠ᵝ U -> Arguments Γ T nil U
| arguments_apply T A B x xs U :
    T ↠ᵝ Π A B -> Derives Γ x A ->
    Arguments Γ (subst B x) xs U ->
    Arguments Γ T (List.cons x xs) U.

Theorem arguments_precompose {n} {Γ : Ctx nat n} T U xs V :
  T ↠ᵝ U -> Arguments Γ U xs V -> Arguments Γ T xs V.
Proof.
  intros HR HA. destruct HA.
  - constructor. eapply rtc_trans; eassumption.
  - eapply arguments_apply; [eapply rtc_trans; eassumption | eassumption | eassumption].
Qed.

Lemma universe_reduct {n} r (T : Term nat n) :
  𝓤 r ↠ᵝ T -> T = 𝓤 r.
Proof.
  intro H. dependent elimination H; [reflexivity |].
  match goal with H : step _ _ (𝓤 _) _ |- _ => inversion H end.
Qed.

(** A joint subject/type exposure and the actual application premises are
    sufficient to recover the canonical prefix.  The arguments need not
    have the literal domain types before conversion stripping. *)
Theorem schema_product_spine {n} {Γ : Ctx nat n} xs M T N U r :
  SchemaExposure M T N U -> Arguments Γ T xs (𝓤 r) ->
  exists A B b, ProductSpine Γ M T N U xs A B b.
Proof.
  revert M T N U. induction xs as [|x xs IH]; intros M T N U HS HA.
  - inversion HA; subst. dependent elimination HS.
    + eexists _, _, _. constructor.
    + match goal with HR : Π _ _ ↠ᵝ 𝓤 _ |- _ =>
        destruct (rtc_Π_repr _ _ _ HR) as [? [? E]]; discriminate end.
  - inversion HA; subst. dependent elimination HS.
    + match goal with HR : 𝓤 _ ↠ᵝ Π _ _ |- _ =>
        pose proof (universe_reduct _ _ HR); discriminate end.
    + match goal with HR : Π _ _ ↠ᵝ Π _ _ |- _ =>
        destruct (rtc_Π_inversion _ _ _ _ HR) as [HD HC] end.
      assert (Htail : Arguments Γ (subst T0 x) xs (𝓤 r)).
      { eapply arguments_precompose; [apply replace_rtc; exact HC | exact H5]. }
      destruct (IH _ _ _ _ (schema_replace _ _ _ _ _ s) Htail) as [C [D [b HE]]].
      exists C, D, b. eapply product_argument; [exact H3 | | exact HE].
      apply def_equiv_prop. eexists. split; [exact HD | reflexivity].
Qed.

Lemma apps_reduction {n} (xs : list (Term nat n)) M N :
  M ↠ᵝ N -> apps M xs ↠ᵝ apps N xs.
Proof.
  revert M N. induction xs; intros M N H; cbn; [exact H |].
  apply IHxs, app_cong_l, H.
Qed.

(** The SAME typed minor premises replay both heads.  Neither a native
    typing inversion nor a correctness-of-types assumption is used. *)
Theorem product_spine_replay {n} {Γ : Ctx nat n} M T N U xs A B b :
  ProductSpine Γ M T N U xs A B b ->
  (Derives Γ M T -> exists a, Derives Γ (Π A B) (𝓤 a)) /\
  (Derives Γ N U -> Derives Γ (lam A B) (Π A (𝓤 b))) /\
  apps M xs ↠ᵝ Π A B /\ apps N xs ↠ᵝ lam A B.
Proof.
  intro d. induction d as [A B a b | A M T N U x X xs C D b dx HX ds IH].
  - split; [intro H; exists a; exact H |].
    split; [intro H; exact H |].
    split; reflexivity.
  - destruct IH as [HM [HN [HRM HRN]]].
    split.
    + intro H. apply HM.
      destruct (derives_apply_convertible H dx HX) as [df].
      constructor. eapply h_subject_step; [exact df | apply step_beta].
    + split.
      * intro H. apply HN.
        destruct (derives_apply_convertible H dx HX) as [df].
        constructor. eapply h_subject_step; [exact df | apply step_beta].
      * split; cbn.
        -- eapply rtc_trans; [apply apps_reduction; apply rtc_in; apply step_beta | exact HRM].
        -- eapply rtc_trans; [apply apps_reduction; apply rtc_in; apply step_beta | exact HRN].
Qed.

(** Reduction inside the resulting product changes the exposed lambda's
    annotation and its function domain together.  This gives the requested
    exact annotated type, rather than merely a convertible native type. *)
Theorem product_spine_reduct {n} {Γ : Ctx nat n} M T N U xs A B b A' B' :
  ProductSpine Γ M T N U xs A B b -> Derives Γ N U ->
  Π A B ↠ᵝ Π A' B' -> Derives Γ (lam A' B') (Π A' (𝓤 b)).
Proof.
  intros HS HN HR.
  destruct (product_spine_replay _ _ _ _ _ _ _ _ HS) as [_ [HE _]].
  destruct (HE HN) as [d].
  destruct (rtc_Π_inversion _ _ _ _ HR) as [HA HB].
  constructor. eapply h_type_reduction.
  - eapply h_subject_reduction; [exact d |].
    transitivity (lam A' B); [apply λ_cong_l; exact HA | apply λ_cong_r; exact HB].
  - apply Π_cong_l. exact HA.
Qed.

(** Head-first replay preserves every exact product target of the original
    spine, even if its supplied reduction first changes annotations or
    arguments.  Confluence to a different product would not suffice here. *)
Theorem product_spine_target {n} {Γ : Ctx nat n} M T N U xs A B b A' B' :
  ProductSpine Γ M T N U xs A B b ->
  apps M xs ↠ᵝ Π A' B' -> Π A B ↠ᵝ Π A' B'.
Proof.
  intro H. induction H; intro HR; cbn in HR; [exact HR |].
  apply IHProductSpine. eapply head_beta_spine_product. exact HR.
Qed.

Theorem schema_spine_exposure {n} {Γ : Ctx nat n} M T N U xs r A B :
  SchemaExposure M T N U -> Arguments Γ T xs (𝓤 r) ->
  Derives Γ N U -> apps M xs ↠ᵝ Π A B ->
  exists b, Derives Γ (lam A B) (Π A (𝓤 b)).
Proof.
  intros HS HA HN HR.
  destruct (schema_product_spine _ _ _ _ _ _ HS HA) as [C [D [b HP]]].
  exists b. eapply product_spine_reduct; [exact HP | exact HN |].
  eapply product_spine_target; eassumption.
Qed.

Print Assumptions arguments_precompose.
Print Assumptions rigid_spine_not_product.
Print Assumptions sort_tail_spine_not_product.
Print Assumptions catalogue_unexposed_sort.
Print Assumptions schema_product_spine.
Print Assumptions apps_reduction.
Print Assumptions product_spine_replay.
Print Assumptions product_spine_reduct.
Print Assumptions product_spine_target.
Print Assumptions schema_spine_exposure.

End HilbertGeneration.
