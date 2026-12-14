From PTSrk Require Import Syntax Context Typing Ranks Reduction Inversions Preservation Congruence AbstractRewriting.
From PTSrk.Combinatory Require Import Core CatalogueHilbert ProductCatalogue HilbertAbstraction CatalogueEconomy ContextualHilbert
  HilbertApplicative HilbertApplicativeTyping.
From PTSrk.MM0Compiler.Forward Require Search.

(** The classifier of the input does not occur in this predicate. Each expansion
    must itself typecheck and reduce forward to the literal annotated subject. *)
Definition represented {n} (Γ : Ctx nat n) (M : Term nat n) := exists (c : HilbertApplicative.Code n) T,
  @typ nat RankSorts n Γ (HilbertApplicative.expand c) T /\ HilbertApplicative.expand c ↠ᵝ M.

Lemma at_classifier {n} {Γ : Ctx nat n} (context : wf Γ) M A :
  @typ nat RankSorts n Γ M A -> represented Γ M ->
  exists c : HilbertApplicative.Code n,
    @typ nat RankSorts n Γ (HilbertApplicative.expand c) A /\ HilbertApplicative.expand c ↠ᵝ M.
Proof.
  intros typed [c [T [h steps]]]. exists c; split; [|exact steps].
  assert (hM : @typ nat RankSorts n Γ M T).
  { eapply subject_reduction'; [exact h|exact context|exact steps]. }
  destruct (type_is_correct _ _ typed context) as [r formation].
  eapply typ_conv; [exact h|exact formation|].
  exact (uniqueness_of_typing _ _ _ _ hM typed).
Qed.

Definition from_subjects M A (typed : @typ nat RankSorts 0 ε M A)
  (subject : represented ε M) (classifier : represented ε A) : Search.certificate_for M A.
Proof.
  apply Search.export, ContextualHilbert.economical_closed_iff.
  destruct (type_is_correct _ _ typed wf_empty) as [r formation].
  destruct (at_classifier wf_empty _ _ typed subject) as [c [hc steps]].
  destruct (at_classifier wf_empty _ _ formation classifier) as [a [ha stepsA]].
  exact (HilbertApplicativeTyping.forward_programs ContextualHilbert.context_empty
    c a M A r hc ha steps stepsA).
Defined.

Theorem remaining_goal : inhabited Search.producer <->
  forall (M A : Term nat 0), @typ nat RankSorts 0 ε M A -> represented ε M.
Proof.
  split.
  - intros producer M A typed.
    pose proof (proj1 Search.forward_obligation producer M A typed) as hilbert.
    apply ContextualHilbert.economical_closed_iff in hilbert.
    destruct (HilbertApplicative.derives_extract _ _ _ hilbert) as [c [hc steps]].
    exists c,A. split; [now apply ContextualHilbert.derives_sound|exact steps].
  - intro covers. constructor. intros M A typed.
    apply (from_subjects _ _ typed (covers _ _ typed)).
    destruct (type_is_correct _ _ typed wf_empty) as [r formation]. exact (covers _ _ formation).
Qed.

Print Assumptions from_subjects.
Print Assumptions remaining_goal.

Lemma reduct {n} {Γ : Ctx nat n} {M N} :
  represented Γ M -> M ↠ᵝ N -> represented Γ N.
Proof.
  intros [c [T [h s]]] r; exists c,T; split; [exact h|etransitivity; eassumption].
Qed.

Lemma application {n} {Γ : Ctx nat n} (context : wf Γ) {f x A B}
  (fn : @typ nat RankSorts n Γ f (Π A B)) (arg : @typ nat RankSorts n Γ x A) :
  represented Γ f -> represented Γ x -> represented Γ (f $ x).
Proof.
  intros hf hx. destruct (at_classifier context _ _ fn hf) as [c [hc sc]].
  destruct (at_classifier context _ _ arg hx) as [d [hd sd]].
  exists (HilbertApplicative.application c d), (subst B (HilbertApplicative.expand d)).
  split; [exact (typ_app A hc hd)|]. cbn [HilbertApplicative.expand].
  transitivity (f $ HilbertApplicative.expand d); [apply app_cong_l|apply app_cong_r]; assumption.
Qed.

(** The input body already consists solely of variables, universes, catalogue
    constants and applications. The output code eliminates its newest variable.
    This is one open induction principle, with no arbitrary native body. *)
Definition bracket := forall n (Γ : Ctx nat n) A a (c : HilbertApplicative.Code (S n)) T,
  ContextualHilbert.Derivation Γ A (𝓤 a) ->
  @typ nat RankSorts (S n) (Γ & A) (HilbertApplicative.expand c) T ->
  represented Γ (lam A (HilbertApplicative.expand c)).

Lemma abstract {n} {Γ : Ctx nat n} (worker : bracket) {A a m}
  (domain : ContextualHilbert.Derivation Γ A (𝓤 a)) :
  represented (Γ & A) m -> represented Γ (lam A m).
Proof.
  intros [c [T [hc sc]]]. eapply reduct.
  - exact (worker _ _ _ _ _ _ domain hc).
  - apply λ_cong_r, sc.
Qed.

Lemma domain_derivation {n} {Γ : Ctx nat n} (ctx : ContextualHilbert.ContextDerivation Γ)
  A a (typed : @typ nat RankSorts n Γ A (𝓤 a)) : represented Γ A ->
  ContextualHilbert.Derives Γ A (𝓤 a).
Proof.
  intro rep. pose (context := ContextualHilbert.derivation_wf (ContextualHilbert.context_universe ctx 0)).
  destruct (at_classifier context _ _ typed rep) as [c [hc steps]].
  destruct (HilbertApplicativeTyping.native_at_sort ctx c a hc) as [d].
  constructor; exact (ContextualHilbert.h_subject_reduction d steps).
Qed.

Lemma product {n} {Γ : Ctx nat n} (context : wf Γ) {A B a b}
  (dom : @typ nat RankSorts n Γ A (𝓤 a)) (cod : @typ nat RankSorts (S n) (Γ & A) B (𝓤 b))
  (hA : represented Γ A) (family : represented Γ (lam A B)) : represented Γ (Π A B).
Proof.
  pose (dP := Core.product_typed Γ a b).
  assert (repP : represented Γ (Core.product a b)).
  { exists (HilbertApplicative.scheme (CatalogueHilbert.Product (ProductCatalogue.P1 a b))),
      (Core.product_type a b). split; [exact dP|reflexivity]. }
  pose (hP := application context dP dom repP hA).
  pose proof (typ_app (𝓤 a) dP dom) as head.
  change (@typ nat RankSorts n Γ (Core.product a b $ A)
    (Π (Π A (𝓤 b)) (𝓤 (Nat.max (S a) b)))) in head.
  pose (h := application context head (typ_λ a dom cod) hP family).
  apply (reduct h). transitivity (Π A (shift (lam A B) $ var fzero)).
  - apply Core.product_beta.
  - apply Π_cong_r, HilbertAbstraction.shifted_lambda_beta.
Qed.

Theorem by_bracketing (worker : bracket) {n} {Γ : Ctx nat n} M A
  (typed : @typ nat RankSorts n Γ M A) : ContextualHilbert.ContextDerivation Γ -> represented Γ M.
Proof.
  induction typed; intro ctx;
    pose (context := ContextualHilbert.derivation_wf (ContextualHilbert.context_universe ctx 0)).
  - exists (HilbertApplicative.universe ℓ),(𝓤 ℓ'); split; [now apply typ_𝓤|reflexivity].
  - destruct (domain_derivation ctx _ _ typed1 (IHtyped1 ctx)) as [dA].
    pose (nested := ContextualHilbert.context_extend ctx dA).
    eapply product; [exact context|exact typed1|exact typed2|exact (IHtyped1 ctx)|].
    exact (abstract worker dA (IHtyped2 nested)).
  - exists (HilbertApplicative.variable i),(Γ !! i); split; [apply typ_var|reflexivity].
  - destruct (domain_derivation ctx _ _ typed1 (IHtyped1 ctx)) as [dA].
    exact (abstract worker dA (IHtyped2 (ContextualHilbert.context_extend ctx dA))).
  - exact (application context typed1 typed2 (IHtyped1 ctx) (IHtyped2 ctx)).
  - exact (IHtyped1 ctx).
Qed.

Definition producer_from_bracket (worker : bracket) : Search.producer :=
  fun M A typed => from_subjects M A typed
    (by_bracketing worker _ _ typed ContextualHilbert.context_empty)
    (let formation := type_is_correct M A typed wf_empty in
     match formation return represented ε A with
     | ex_intro _ r h => by_bracketing worker _ _ h ContextualHilbert.context_empty end).
Print Assumptions application.
Print Assumptions by_bracketing.
Print Assumptions producer_from_bracket.
