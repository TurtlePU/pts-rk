From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Typing Ranks DefEq Inversions Preservation.

(** A finite tree records the native type data used at each application.
    Both annotations of the operator's product have their own subtrees. *)
Inductive tree : forall {n}, Ctx nat n -> Term nat n -> Type :=
| universe {n} (Γ : Ctx nat n) r : tree Γ (𝓤 r)
| variable {n} (Γ : Ctx nat n) i : tree Γ (var i)
| product {n} {Γ : Ctx nat n} {D E} a b :
    Γ ⊢ D ⇐ 𝓤 a -> Γ & D ⊢ E ⇐ 𝓤 b ->
    tree Γ D -> tree (Γ & D) E -> tree Γ (Π D E)
| abstraction {n} {Γ : Ctx nat n} {D M} a :
    Γ ⊢ D ⇐ 𝓤 a -> tree Γ D -> tree (Γ & D) M -> tree Γ (lam D M)
| application {n} {Γ : Ctx nat n} {D E f x} a b :
    Γ ⊢ D ⇐ 𝓤 a -> Γ & D ⊢ E ⇐ 𝓤 b ->
    Γ ⊢ f ⇐ Π D E -> Γ ⊢ x ⇐ D ->
    tree Γ D -> tree (Γ & D) E -> tree Γ f -> tree Γ x -> tree Γ (f $ x).
Derive Signature for tree.

(** Renaming is used for the surviving variables of a simultaneous
    substitution, including those underneath the hidden codomain binder. *)
Definition renames {n m} (Γ : Ctx nat n) (Δ : Ctx nat m) (ρ : Fin n -> Fin m) :=
  forall i, Δ !! ρ i = rename ρ (Γ !! i).

Lemma extend_renaming {n m Γ Δ} {ρ : Fin n -> Fin m} D : renames Γ Δ ρ ->
  renames (Γ & D) (Δ & rename ρ D) (weak ρ).
Proof.
  intros h i. dependent elimination i; cbn; unfold shift; rewrite !rename_comp;
    try rewrite h; unfold shift; try rewrite !rename_comp; reflexivity.
Qed.

Lemma rename_typing {n Γ M A} (d : @typ nat RankSorts n Γ M A) :
  forall m (Δ : Ctx nat m) ρ, renames Γ Δ ρ -> Δ ⊢ rename ρ M ⇐ rename ρ A.
Proof.
  induction d; intros m Δ ρ env; cbn.
  - now constructor.
  - eapply typ_Π; eauto using extend_renaming.
  - rewrite <- env; constructor.
  - eapply typ_λ; eauto using extend_renaming.
  - rewrite rename_subst. eapply typ_app; eauto.
  - eapply typ_conv; eauto using rename_equiv.
Qed.

Local Ltac rename_field ρ env :=
  try solve [eauto using extend_renaming];
  match goal with
  | h : typ _ _ _ |- _ => first [exact (rename_typing h _ _ ρ env) |
      exact (rename_typing h _ _ _ (extend_renaming _ env))]
  end.

Lemma rename_tree {n Γ M} (d : @tree n Γ M) :
  forall m (Δ : Ctx nat m) ρ, renames Γ Δ ρ -> tree Δ (rename ρ M).
Proof.
  induction d; intros m Δ ρ env; cbn.
  - constructor.
  - constructor.
  - eapply (product a b);
      rename_field ρ env.
  - eapply (abstraction a);
      rename_field ρ env.
  - eapply (application (D := rename ρ D) (E := rename (weak ρ) E) a b);
      rename_field ρ env.
Defined.

Definition weak_tree {n Γ M} (d : @tree n Γ M) D : tree (Γ & D) (shift M) :=
  rename_tree d _ (Γ & D) fsucc (fun i => eq_refl).

Definition substitutes {n m} (Γ : Ctx nat n) (Δ : Ctx nat m) (σ : Fin n -> Term nat m) :=
  forall i, Δ ⊢ σ i ⇐ replace σ (Γ !! i).

Lemma above_shift {n m} (σ : Fin n -> Term nat m) T :
  replace (transpose σ) (shift T) = shift (replace σ T).
Proof. unfold shift. rewrite replace_rename, rename_replace; reflexivity. Qed.

Lemma extend_substitution {n m Γ Δ} {σ : Fin n -> Term nat m} D : substitutes Γ Δ σ ->
  substitutes (Γ & D) (Δ & replace σ D) (transpose σ).
Proof.
  intros env i. dependent elimination i as [fzero|fsucc i].
  - change (Δ & replace σ D ⊢ var fzero ⇐ replace (transpose σ) (shift D)). rewrite above_shift.
    exact (@typ_var nat RankSorts _ (Δ & replace σ D) fzero).
  - change (Δ & replace σ D ⊢ shift (σ i) ⇐ replace (transpose σ) (shift (Γ !! i))).
    rewrite above_shift. now apply weakening.
Qed.

Lemma replace_typing {n Γ M A} (d : @typ nat RankSorts n Γ M A) :
  forall m (Δ : Ctx nat m) σ, substitutes Γ Δ σ -> Δ ⊢ replace σ M ⇐ replace σ A.
Proof.
  induction d; intros m Δ σ env; cbn.
  - now constructor.
  - eapply typ_Π; eauto using extend_substitution.
  - apply env.
  - eapply typ_λ; eauto using extend_substitution.
  - rewrite replace_subst. eapply typ_app; eauto.
  - eapply typ_conv; eauto using replace_equiv.
Qed.

Lemma extend_images {n m} (Δ : Ctx nat m) (σ : Fin n -> Term nat m) D :
  (forall i, tree Δ (σ i)) -> forall i, tree (Δ & D) (transpose σ i).
Proof.
  intros h i. dependent elimination i as [fzero|fsucc i]; cbn.
  - constructor.
  - apply weak_tree, h.
Defined.

Local Ltac replace_field σ env :=
  try solve [eauto using extend_substitution, extend_images];
  match goal with
  | h : typ _ _ _ |- _ => first [exact (replace_typing h _ _ σ env) |
      exact (replace_typing h _ _ _ (extend_substitution _ env))]
  end.

Lemma replace_tree {n Γ M} (d : @tree n Γ M) :
  forall m (Δ : Ctx nat m) σ, substitutes Γ Δ σ ->
  (forall i, tree Δ (σ i)) -> tree Δ (replace σ M).
Proof.
  induction d; intros m Δ σ env images; cbn.
  - constructor.
  - apply images.
  - eapply (product a b);
      replace_field σ env.
  - eapply (abstraction a);
      replace_field σ env.
  - eapply (application (D := replace σ D) (E := replace (transpose σ) E) a b);
      replace_field σ env.
Defined.

Lemma substitute {n Γ D E x} (d : @tree (S n) (Γ & D) E)
  (arg : Γ ⊢ x ⇐ D) (dx : tree Γ x) : tree Γ (subst E x).
Proof.
  apply (replace_tree d _ Γ (fin_match x (@var nat n))).
  - intros i. dependent elimination i as [fzero|fsucc i]; cbn;
      unfold shift; rewrite replace_rename; cbn; rewrite replace_var; auto using typ_var.
  - intros i. dependent elimination i as [fzero|fsucc i]; cbn; auto using variable.
Defined.

Definition covered {n} (Γ : Ctx nat n) := forall i, inhabited (tree Γ (Γ !! i)).

Lemma extend_covered {n} {Γ : Ctx nat n} {D} (env : covered Γ) (d : tree Γ D) :
  covered (Γ & D).
Proof.
  intros i. dependent elimination i as [fzero|fsucc i]; cbn.
  - constructor. apply weak_tree, d.
  - destruct (env i) as [v]. constructor. apply weak_tree, v.
Qed.

Definition parts {n} {Γ : Ctx nat n} {D E} (p : tree Γ (Π D E)) :
  sigT (fun a : nat => sigT (fun b : nat => ((Γ ⊢ D ⇐ 𝓤 a) * (Γ & D ⊢ E ⇐ 𝓤 b) *
    tree Γ D * tree (Γ & D) E)%type)).
Proof. dependent elimination p. eauto 8. Defined.

Theorem cover {n Γ M A} (h : @typ nat RankSorts n Γ M A) :
  wf Γ -> covered Γ -> inhabited (tree Γ M * tree Γ A).
Proof.
  induction h; intros ctx env.
  - constructor; split; constructor.
  - destruct (IHh1 ctx env) as [[d _]].
    destruct (IHh2 (wf_cons ℓₜ ctx h1) (extend_covered env d)) as [[e _]].
    constructor; split; [eapply product; eassumption|constructor].
  - destruct (env i) as [d]. constructor; split; [constructor|exact d].
  - destruct (IHh1 ctx env) as [[d _]]. pose (nested := wf_cons ℓ ctx h1).
    destruct (IHh2 nested (extend_covered env d)) as [[mb tb]].
    destruct (type_is_correct _ _ h2 nested) as [r formed].
    constructor; split; [eapply abstraction|eapply product]; eassumption.
  - destruct (IHh1 ctx env) as [[f p]], (IHh2 ctx env) as [[x _]].
    destruct (parts p) as [a [b [[[hd he] d] e]]].
    constructor; split.
    + exact (application a b hd he h1 h2 d e f x).
    + exact (substitute e h2 x).
  - destruct (IHh1 ctx env) as [[m _]], (IHh2 ctx env) as [[a _]]. now constructor.
Qed.

Theorem closed_pair {M A} (h : @typ nat RankSorts 0 ε M A) :
  inhabited (tree ε M * tree ε A).
Proof. apply cover; [exact h|constructor|intros i; inversion i]. Qed.

Print Assumptions substitute.
Print Assumptions parts.
Print Assumptions cover.
Print Assumptions closed_pair.
