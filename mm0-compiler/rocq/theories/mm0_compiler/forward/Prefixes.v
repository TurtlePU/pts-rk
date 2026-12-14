From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction Typing Inversions Preservation
  Ranks Congruence AbstractRewriting.
From PTSrk.Combinatory Require Import CatalogueHilbert ProductCatalogue ProductExposure
  ContextualHilbert ContextualSubstitution HilbertAbstraction.
From PTSrk.MM0Compiler.Forward Require Import Families.

Import CatalogueHilbert ContextualHilbert ProductExposure.

Fixpoint telescope {k} (Ω : Ctx nat k) : Term nat k -> Term nat 0 :=
  match Ω with ε => fun t => t | G & D => fun t => telescope G (Π D t) end.
Fixpoint abstract {k} (Ω : Ctx nat k) : Term nat k -> Term nat 0 :=
  match Ω with ε => fun t => t | G & D => fun t => abstract G (lam D t) end.

Lemma exposure_under {k} (Ω : Ctx nat k) T U :
  ProductCatalogue.expose_product T = Some U ->
  ProductCatalogue.expose_product (abstract Ω T) = Some (abstract Ω U).
Proof. revert T U. induction Ω; intros; cbn; auto. apply IHΩ; cbn; now rewrite H. Qed.

Lemma strip_schema {k} (Ω : Ctx nat k) M N T U :
  SchemaExposure (abstract Ω M) T (abstract Ω N) U ->
  exists V W, T = telescope Ω V /\ U = telescope Ω W /\ SchemaExposure M V N W.
Proof.
  revert M N T U. induction Ω as [|k Ω IH D]; intros M N T U h.
  - exists T,U; auto.
  - destruct (IH _ _ _ _ h) as [V [W [-> [-> body]]]].
    dependent elimination body. do 2 eexists; repeat split; eauto.
Qed.

Lemma expose_next {k} (Ω : Ctx nat k) D T c :
  expand_type_code c = abstract Ω (Π D T) ->
  exists h b, subject h = abstract Ω (lam D T) /\
    declared_type h = telescope Ω (Π D (𝓤 b)).
Proof.
  intro eq. pose proof (exposure_under Ω _ _ (eq_refl :
    ProductCatalogue.expose_product (Π D T) = Some (lam D T))) as next.
  rewrite <- eq in next. destruct c as [r|l]; [discriminate|].
  destruct (derive_exposure _ _ next) as [h [tag [eh _]]].
  pose proof (catalogue_schema_exposure _ _ tag) as schema.
  cbn in eq. rewrite eq, eh in schema.
  destruct (strip_schema _ _ _ _ _ schema) as [V [W [_ [target body]]]].
  dependent elimination body. exists h,b. auto.
Qed.

Lemma exposed_type {k} (Ω : Ctx nat k) l T : declared_type l = telescope Ω T ->
  exists c, expand_type_code c = abstract Ω T.
Proof.
  revert T. induction Ω as [|k Ω IH D]; intros T e.
  - exists (type_code l). now rewrite type_code_exact.
  - destruct (IH _ e) as [c hc]. destruct (expose_next _ _ _ _ hc) as [h [b [s _]]].
    exists (SchemeCode h). exact s.
Qed.

Definition empty_images {n} : Fin 0 -> Term nat n := fun i => match i with end.

Inductive inputs {n} (Γ : Ctx nat n) : forall {k}, Ctx nat k ->
  (Fin k -> Term nat n) -> list (Term nat n) -> Prop :=
| no_inputs : inputs Γ ε empty_images nil
| add_input {k} {Ω : Ctx nat k} {σ xs} D x : inputs Γ Ω σ xs ->
    Γ ⊢ x ⇐ replace σ D -> rich Γ x ->
    inputs Γ (Ω & D) (fin_match x σ) (xs ++ (x :: nil)).

Lemma open_step {n k} (σ : Fin k -> Term nat n) x T :
  subst (replace (transpose σ) T) x = replace (fin_match x σ) T.
Proof.
  unfold subst. rewrite replace_replace. apply replace_ext; intro i.
  dependent elimination i; cbn; auto. unfold shift. rewrite replace_rename. apply replace_var.
Qed.

Lemma snoc_apps {n} (xs : list (Term nat n)) M x :
  apps M (xs ++ (x :: nil)) = apps M xs $ x.
Proof. revert M. induction xs; intro M; cbn; auto. Qed.

Lemma open_abstract {n Γ k Ω σ xs} (p : @inputs n Γ k Ω σ xs) T :
  apps (lift_closed (abstract Ω T)) xs ↠ᵝ replace σ T.
Proof.
  revert T; induction p; intro T.
  - cbn. rewrite ContextualSubstitution.replace_closed. reflexivity.
  - rewrite snoc_apps. transitivity (replace σ (lam D T) $ x).
    + apply app_cong_l, IHp.
    + rewrite <- open_step. apply rtc_in, step_beta.
Qed.

(** Closing under a prefix of any physical catalogue telescope also builds
    the family needed by the last application. Applying the same induction
    hypothesis to its exposed label uses the strictly shorter prefix. *)
Theorem realize {n Γ k Ω σ xs} (p : @inputs n Γ k Ω σ xs) (ctx : wf Γ)
  (env : environment Γ) : forall l T, declared_type l = telescope Ω T ->
  rich Γ (apps (lift_closed (subject l)) xs) /\
  Γ ⊢ apps (lift_closed (subject l)) xs ⇐ replace σ T.
Proof.
  induction p; intros l T e.
  - split; [apply atom|]. cbn in e |- *. rewrite ContextualSubstitution.replace_closed, <- e.
    eapply Decoration.rename_typing; [exact (atom_sound l)|intros i; inversion i].
  - destruct (IHp _ _ e) as [rf hf].
    destruct (exposed_type Ω l (Π D T) e) as [c code].
    destruct (expose_next _ _ _ _ code) as [h [b [es et]]].
    destruct (IHp _ _ et) as [re _].
    rewrite es in re. rewrite snoc_apps. split.
    + eapply (apply_family ctx env hf);
        try eassumption. eapply reduct; [exact re|exact (open_abstract p (lam D T))].
    + rewrite <- open_step. exact (typ_app _ hf H).
Qed.

Print Assumptions realize.

(** Recover the types of a prefix's actual arguments from one native typing
    of the applied head, even when that typing converted a premise. *)
Inductive slots {n} (Γ : Ctx nat n) : forall {k}, Ctx nat k ->
  (Fin k -> Term nat n) -> list (Term nat n) -> Prop :=
| start : slots Γ ε empty_images nil
| push {k} {Ω : Ctx nat k} {σ xs} D x : slots Γ Ω σ xs -> rich Γ x ->
    slots Γ (Ω & D) (fin_match x σ) (xs ++ (x :: nil)).

Lemma provision {n Γ k Ω σ xs} (s : @slots n Γ k Ω σ xs)
  (ctx : wf Γ) (env : environment Γ) : forall l T Z,
  declared_type l = telescope Ω T -> Γ ⊢ apps (lift_closed (subject l)) xs ⇐ Z ->
  inputs Γ Ω σ xs.
Proof.
  induction s; intros l T Z e typed; [constructor|].
  rewrite snoc_apps in typed.
  destruct (app_inversion RankSorts _ _ _ typed) as [B [C [fn [arg _]]]].
  pose proof (IHs _ _ _ e fn) as prev.
  destruct (realize prev ctx env _ _ e) as [_ original].
  pose proof (uniqueness_of_typing _ _ _ _ fn original) as same.
  destruct (DefEq.equiv_Π_inversion _ _ _ _ same) as [eq _].
  destruct (type_is_correct _ _ original ctx) as [r form].
  destruct (Π_inversion RankSorts _ _ _ form) as [a [b [c [_ [dom _]]]]].
  constructor; eauto using typ_conv.
Qed.

Lemma native_prefix {n Γ k Ω σ xs} (s : @slots n Γ k Ω σ xs)
  (ctx : wf Γ) (env : environment Γ) l T Z (e : declared_type l = telescope Ω T)
  (typed : Γ ⊢ apps (lift_closed (subject l)) xs ⇐ Z) :
  rich Γ (apps (lift_closed (subject l)) xs).
Proof. exact (proj1 (realize (provision s ctx env _ _ _ e typed) ctx env _ _ e)). Qed.

Print Assumptions native_prefix.
