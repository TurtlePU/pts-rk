From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction Ranks SN AbstractRewriting.
From PTSrk.Combinatory Require Import ContextualHilbert ProductExposure
  HilbertGeneration HilbertApplicative HilbertSpines HilbertNeutral
  HilbertNeutralSpines CatalogueHilbert CatalogueShapes.

(** Product generation for the literal independent H+ calculus.
    Native normalization is used only as an external well-founded measure
    for shortening actual beta-reducing applicative codes.  It supplies no
    Hilbert typing premises. *)
Module HilbertProductGeneration.
Import ContextualHilbert ProductExposure HilbertGeneration HilbertApplicative
  HilbertSpines HilbertNeutral HilbertNeutralSpines.

Lemma typed_arguments_erase {n} {Gamma : Ctx nat n} T xs U :
  TypedArguments Gamma T xs U -> Arguments Gamma T (List.map expand xs) U.
Proof.
  intro d. induction d; cbn.
  - constructor. assumption.
  - eapply arguments_apply; [eassumption | | exact IHd].
    constructor. exact (headed_forget h).
Qed.

Lemma schema_rename {m n} (rho : Fin m -> Fin n) M T N U :
  SchemaExposure M T N U ->
  SchemaExposure (rename rho M) (rename rho T) (rename rho N) (rename rho U).
Proof.
  intro H. revert n rho. induction H; intros; cbn; constructor; auto.
Qed.

Lemma sort_tail_rename {m n} (rho : Fin m -> Fin n) M :
  SortTail M -> SortTail (rename rho M).
Proof. intro H. revert n rho. induction H; intros; cbn; constructor; auto. Qed.

Definition PositiveBeta {n} (M N : Term nat n) : Prop :=
  exists P, M →ᵝ P /\ P ↠ᵝ N.

Lemma strict_step {n} (M N : Term nat n) : M →ᵝ N -> PositiveBeta M N.
Proof. intro H. exists N. split; [exact H | reflexivity]. Qed.

Lemma sn_strict {n} (M : Term nat n) : sn M -> SN.Acc PositiveBeta M.
Proof.
  intro H. induction H as [M next IH]. constructor.
  intros N [P [HMP HPN]].
  eapply acc_steps; [| exact (IH P HMP)].
  eapply rtc_map; [| exact HPN].
  intros. apply strict_step. assumption.
Qed.

Lemma product_exposure_acc {n} {Gamma : Ctx nat n} M :
  SN.Acc PositiveBeta M -> forall (c : Code n) r,
  expand c = M -> Headed Gamma c (𝓤 r) -> forall A B,
  M ↠ᵝ Π A B -> exists b, Derives Gamma (lam A B) (Π A (𝓤 b)).
Proof.
  intro HSN. induction HSN as [M next IH].
  intros c r E hc A B HR. subst M.
  destruct (flatten hc) as [h T xs dh E args]. subst c.
  destruct dh as [D i | D i | D l].
  - exfalso. rewrite expand_code_apps in HR. cbn in HR.
    eapply rigid_spine_not_product; [apply rigid_variable | exact HR].
  - exfalso. rewrite expand_code_apps in HR. cbn in HR.
    eapply rigid_spine_not_product; [apply rigid_universe | exact HR].
  - destruct (CatalogueHilbert.exposure l) as [l'|] eqn:HE.
    + eapply (schema_spine_exposure
        (lift_closed (CatalogueHilbert.subject l))
        (lift_closed (CatalogueHilbert.declared_type l))
        (lift_closed (CatalogueHilbert.subject l'))
        (lift_closed (CatalogueHilbert.declared_type l'))
        (List.map expand xs) r A B).
      * unfold lift_closed. apply schema_rename, catalogue_schema_exposure, HE.
      * exact (typed_arguments_erase _ _ _ args).
      * constructor. exact (context_scheme D l').
      * rewrite expand_code_apps in HR. exact HR.
    + destruct (CatalogueShapes.expected_neutral_tail l) as [body|] eqn:HN.
      * assert (Hne : CatalogueShapes.expected_neutral_tail l <> None).
        { rewrite HN. discriminate. }
        destruct (neutral_shortening l xs r Hne
          (typed_arguments_convertible _ _ _ args)) as [c' [HC HS]].
        destruct (convertible_sort HC) as [hc'].
        eapply (IH (expand c') (strict_native _ _ HS) c' r eq_refl hc').
        eapply strict_product; [exact HS | exact HR].
      * exfalso. rewrite expand_code_apps in HR. cbn in HR.
        eapply sort_tail_spine_not_product; [| exact HR].
        unfold lift_closed. apply sort_tail_rename, catalogue_unexposed_sort;
          [exact HE | rewrite CatalogueShapes.neutral_tail_exact; exact HN].
Qed.

Theorem headed_product_exposure {n} {Gamma : Ctx nat n} c r A B :
  Headed Gamma c (𝓤 r) -> expand c ↠ᵝ Π A B ->
  exists b, Derives Gamma (lam A B) (Π A (𝓤 b)).
Proof.
  intros hc HR. pose (d := headed_forget hc).
  pose proof (Ranks.strong_normalization Gamma (expand c) (𝓤 r)
    (derivation_wf d) (derivation_sound d)) as HSN.
  exact (product_exposure_acc _ (sn_strict _ HSN) c r eq_refl hc A B HR).
Qed.

(** Unrestricted H+ product exposure: the source derivation may contain
    arbitrary weakening, conversion, and subject/type reduction. *)
Theorem product_exposure {n} {Gamma : Ctx nat n} A B r :
  Derives Gamma (Π A B) (𝓤 r) ->
  exists b, Derives Gamma (lam A B) (Π A (𝓤 b)).
Proof.
  intros [d]. destruct (headed_extract d) as [c [T [[hc] [HR HT]]]].
  rewrite (HilbertApplicative.universe_reduct _ _ HT) in hc.
  exact (headed_product_exposure _ _ _ _ hc HR).
Qed.

Print Assumptions typed_arguments_erase.
Print Assumptions schema_rename.
Print Assumptions sort_tail_rename.
Print Assumptions sn_strict.
Print Assumptions headed_product_exposure.
Print Assumptions product_exposure.

End HilbertProductGeneration.
