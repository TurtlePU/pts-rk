From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction Typing Preservation Inversions
  Ranks DefEq Congruence AbstractRewriting.
From PTSrk.Combinatory Require Import Core IdentityCatalogue CatalogueHilbert HilbertApplicative ContextualHilbert.
From PTSrk.MM0Compiler.Forward Require Decoration Representation.
Import ContextualHilbert.

(** An application retains an independently representable domain convertible
    to its native domain. Its family child reduces to the literal lambda.
    This information survives another round of abstraction. *)
Inductive rich {n} (Γ : Ctx nat n) : Term nat n -> Prop :=
| universe r : rich Γ (𝓤 r)
| variable i : rich Γ (var i)
| atom l : rich Γ (lift_closed (CatalogueHilbert.subject l))
| reduct {M N} : rich Γ M -> M ↠ᵝ N -> rich Γ N
| call {B C D f x} b c : Γ ⊢ D ⇐ 𝓤 b -> D =ᵝ B ->
    Γ ⊢ B ⇐ 𝓤 b -> Γ & B ⊢ C ⇐ 𝓤 c ->
    Γ ⊢ f ⇐ Π B C -> Γ ⊢ x ⇐ B ->
    rich Γ D -> rich Γ (lam B C) -> rich Γ f -> rich Γ x -> rich Γ (f $ x).

Definition environment {n} (Γ : Ctx nat n) := forall i, rich Γ (Γ !! i).

Theorem erase {n Γ M} (h : @rich n Γ M) : wf Γ -> Representation.represented Γ M.
Proof.
  intro ctx. induction h.
  - exists (HilbertApplicative.universe r),(𝓤 0); split; [constructor; reflexivity|reflexivity].
  - exists (HilbertApplicative.variable i),(Γ !! i); split; [apply typ_var|reflexivity].
  - exists (HilbertApplicative.scheme l),(lift_closed (CatalogueHilbert.declared_type l)).
    split; [|reflexivity]. eapply Decoration.rename_typing;
      [exact (CatalogueHilbert.atom_sound l)|intros i; inversion i].
  - eapply Representation.reduct; eassumption.
  - eapply Representation.application; eassumption.
Qed.

Lemma atom_type {n} (Γ : Ctx nat n) l : rich Γ (lift_closed (CatalogueHilbert.declared_type l)).
Proof.
  rewrite <- CatalogueHilbert.type_code_exact. destruct (CatalogueHilbert.type_code l);
    [apply universe|apply atom].
Qed.

Lemma pi_congruent {n} {B D : Term nat n} {C E} :
  B =ᵝ D -> C =ᵝ E -> Π B C =ᵝ Π D E.
Proof.
  rewrite !def_equiv_prop. intros [d [bd dd]] [e [ce ee]].
  exists (Π d e). split; etransitivity; [apply Π_cong_l|apply Π_cong_r|apply Π_cong_l|apply Π_cong_r]; eassumption.
Qed.

Lemma constant_sort {n} (Γ : Ctx nat n) D b c (hd : Γ ⊢ D ⇐ 𝓤 b) :
  rich Γ D -> rich Γ (lam D (𝓤 c)).
Proof.
  intro rd. pose (l := CatalogueHilbert.Identity (IdentityCatalogue.I7 b c)).
  eapply reduct with (M := lift_closed (CatalogueHilbert.subject l) $ D).
  - eapply (call Γ (D := 𝓤 b) (B := 𝓤 b) (C := Π (var fzero) (𝓤 0)) 0 (S b)).
    + constructor. reflexivity.
    + reflexivity.
    + constructor. reflexivity.
    + exact (typ_Π b 0 (S b) (@typ_var nat RankSorts _ (Γ & 𝓤 b) fzero)
        (@typ_𝓤 nat RankSorts _ _ 0 0 eq_refl) eq_refl).
    + exact (IdentityCatalogue.scheme_typed Γ (IdentityCatalogue.I7 b c)).
    + exact hd.
    + constructor.
    + exact (atom Γ (CatalogueHilbert.Identity (IdentityCatalogue.I6 b 0))).
    + apply atom.
    + exact rd.
  - apply rtc_in, step_beta.
Qed.

(** Regularity for the enriched programs. Applying the family child to the
    very same argument builds the application's classifier program. *)
Theorem classifier {n Γ M} (h : @rich n Γ M) : wf Γ -> environment Γ ->
  exists T, Γ ⊢ M ⇐ T /\ rich Γ T.
Proof.
  intros ctx env; induction h.
  - exists (𝓤 0); split; [constructor; reflexivity|constructor].
  - exists (Γ !! i); split; [apply typ_var|apply env].
  - exists (lift_closed (CatalogueHilbert.declared_type l)); split; [|apply atom_type].
    eapply Decoration.rename_typing; [exact (CatalogueHilbert.atom_sound l)|intros i; inversion i].
  - destruct IHh as [T [t d]]. exists T; split; [eapply subject_reduction'|]; eassumption.
  - exists (subst C x); split; [eapply typ_app; eassumption|].
    assert (fc : Γ ⊢ lam B C ⇐ Π D (𝓤 c)).
    { eapply typ_conv; [exact (typ_λ b H1 H2)| |].
      - exact (typ_Π b 0 (S b) H (@typ_𝓤 nat RankSorts _ _ c 0 eq_refl) eq_refl).
      - apply pi_congruent; [symmetry|reflexivity]; assumption. }
    assert (xd : Γ ⊢ x ⇐ D) by (eapply typ_conv; [eassumption|exact H|symmetry; assumption]).
    eapply reduct with (M := lam B C $ x); [|apply rtc_in, step_beta].
    eapply (call Γ (D := D) (B := D) (C := 𝓤 c) b 0);
      eauto using constant_sort; try reflexivity; constructor; reflexivity.
Qed.

Lemma apply_family {n} {Γ : Ctx nat n} {B C f x}
  (ctx : wf Γ) (env : environment Γ) (fn : Γ ⊢ f ⇐ Π B C) (arg : Γ ⊢ x ⇐ B) :
  rich Γ (lam B C) -> rich Γ f -> rich Γ x -> rich Γ (f $ x).
Proof.
  intros family rf rx. destruct (classifier rx ctx env) as [D [xd rd]].
  destruct (type_is_correct _ _ xd ctx) as [r dr].
  destruct (type_is_correct _ _ fn ctx) as [s prod].
  destruct (Π_inversion RankSorts _ _ _ prod) as [a [b [k [_ [ha [hb _]]]]]].
  pose proof (uniqueness_of_typing _ _ _ _ xd arg) as eq.
  pose proof (type_stability _ _ _ _ _ dr ha ctx eq) as ranks.
  apply equiv_𝓤_inversion in ranks. subst r.
  exact (call Γ a b dr eq ha hb fn arg rd family rf rx).
Qed.

Lemma rename_rich {n Γ M} (h : @rich n Γ M) : forall m (Δ : Ctx nat m) ρ,
  Decoration.renames Γ Δ ρ -> rich Δ (rename ρ M).
Proof.
  induction h; intros m Δ ρ env; cbn.
  - constructor.
  - constructor.
  - unfold lift_closed. rewrite rename_comp.
    replace (rename _ _) with (@lift_closed m (CatalogueHilbert.subject l)); [apply atom|].
    unfold lift_closed. apply rename_ext. intro i; inversion i.
  - eapply reduct; eauto using rename_rtc.
  - eapply (call Δ (D := rename ρ D) (B := rename ρ B) (C := rename (weak ρ) C) b c);
      eauto using rename_equiv;
      first [match goal with h : typ _ _ _ |- _ => first
        [exact (Decoration.rename_typing h _ _ ρ env)|
         exact (Decoration.rename_typing h _ _ _ (Decoration.extend_renaming _ env))] end|
        change (rich Δ (rename ρ (lam B C))); auto].
Qed.

Definition weaken {n Γ M} (h : @rich n Γ M) A : rich (Γ & A) (shift M) :=
  rename_rich h _ (Γ & A) fsucc (fun i => eq_refl).

Lemma extend {n} {Γ : Ctx nat n} A : environment Γ -> rich Γ A -> environment (Γ & A).
Proof. intros env d i. dependent elimination i; cbn; apply weaken; auto. Qed.

Print Assumptions classifier.
Print Assumptions apply_family.
