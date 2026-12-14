From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Typing Ranks Reduction AbstractRewriting Congruence.
From PTSrk.Combinatory Require Import ContextualHilbert HilbertApplicative
  HilbertApplicativeTyping HilbertRegularity HilbertProductGeneration HilbertFamily
  HilbertAbstraction CatalogueEconomy.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Forward Require Search Lower.
Import ContextualHilbert.
Local Abbreviation v0 := (var fzero).

(** A fixed operator f : Π(y:D).B applied to an argument G that may mention
    the current binder x:A. B itself may mention y. Exposure of f's actual
    product supplies the family lambda. *)
Definition opened {n} (B : Term nat (S n)) (G : Term nat (S n)) :=
  subst (rename (weak (@fsucc n)) B) G.

Theorem compose {n} {Γ : Ctx nat n} {A D f G B a d}
  (dA : Derivation Γ A (𝓤 a)) (dD : Derivation Γ D (𝓤 d))
  (df : Derivation Γ f (Π D B))
  (dg : Derivation Γ (lam A G) (Π A (shift D))) :
  Derives Γ (lam A (shift f $ G)) (Π A (opened B G)).
Proof.
  destruct (HilbertRegularity.derivation_type_correct df) as [r [prod]].
  destruct (HilbertProductGeneration.product_exposure D B r (inhabits prod)) as [b [family]].
  pose (openG := HilbertAbstraction.shifted_lambda_beta A G).
  pose (openB := HilbertAbstraction.shifted_lambda_beta D B).
  assert (family_beta : Π D (shift (lam D B) $ v0) ↠ᵝ Π D B) by (apply Π_cong_r, openB).
  pose (composed := HilbertFamily.postcompose_reduced dA dD family df dg family_beta).
  constructor. eapply h_type_reduction.
  - eapply h_subject_reduction; [exact composed|].
    apply λ_cong_r, app_cong_r, openG.
  - apply Π_cong_r. transitivity (shift (lam D B) $ G).
    + apply app_cong_r, openG.
    + apply rtc_in, step_beta.
Qed.

(** Both children may depend on the bound variable, including the argument's
    type B. When the application forms a type, its binary codomain family is
    the constant sort. Recover B from the actual argument typing and construct
    that binary family with the existing catalogue. *)
Theorem family_application {n} {Γ : Ctx nat n} {A a B F G c}
  (dA : Derivation Γ A (𝓤 a))
  (df : Derivation Γ (lam A F) (Π A (Π B (𝓤 c))))
  (dg : Derivation Γ (lam A G) (Π A B)) :
  Derives Γ (lam A (F $ G)) (Π A (𝓤 c)).
Proof.
  destruct (HilbertRegularity.derivation_type_correct dg) as [r [prod]].
  destruct (HilbertProductGeneration.product_exposure A B r (inhabits prod)) as [b [family]].
  pose (binary := HilbertFamily.sort_lambda_family dA family c).
  assert (typed_family : Derivation Γ (lam A (lam B (𝓤 c))) (Π A (Π B (𝓤 0)))).
  { eapply h_type_reduction.
    - eapply h_subject_reduction; [exact binary|].
      apply λ_cong_r, λ_cong_l, HilbertAbstraction.shifted_lambda_beta.
    - apply Π_cong_r, Π_cong_l, HilbertAbstraction.shifted_lambda_beta. }
  constructor. exact (HilbertAbstraction.application_abstract dA family typed_family df dg).
Qed.

(** Body grammar for abstraction over any previously represented context.
    No constructor assumes a proof of the abstraction being built. [fixed]
    and [apply_fixed] consume already derived outer judgments. *)
Inductive body {n} (Γ : Ctx nat n) (A : Term nat n) :
  Term nat (S n) -> Term nat (S n) -> Prop :=
| bound : body Γ A v0 (shift A)
| fixed {m T} : Derives Γ m T -> body Γ A (shift m) (shift T)
| apply_fixed {f D B G d} :
    Derives Γ D (𝓤 d) -> Derives Γ f (Π D B) -> body Γ A G (shift D) ->
    body Γ A (shift f $ G) (opened B G)
| apply_family {F G B c} : body Γ A F (Π B (𝓤 c)) -> body Γ A G B ->
    body Γ A (F $ G) (𝓤 c).

Lemma opened_var {n} (B : Term nat (S n)) : opened B v0 = B.
Proof.
  unfold opened, subst. rewrite replace_rename.
  transitivity (replace (fun i => var i) B); [|apply replace_var].
  apply replace_ext. intros i; dependent elimination i; reflexivity.
Qed.

Lemma variable_call {n} {Γ : Ctx nat n} {A a f T} :
  Derives Γ A (𝓤 a) -> Derives Γ f (Π A T) -> body Γ A (shift f $ v0) T.
Proof.
  intros HA Hf. rewrite <- (opened_var T).
  eapply apply_fixed; [exact HA|exact Hf|apply bound].
Qed.

Theorem abstract_body {n} {Γ : Ctx nat n} {A a M T} :
  Derives Γ A (𝓤 a) -> body Γ A M T -> Derives Γ (lam A M) (Π A T).
Proof.
  intros [dA] h. induction h.
  - constructor; exact (HilbertAbstraction.identity_abstract dA).
  - destruct H as [dm]. destruct (HilbertRegularity.derivation_type_correct dm) as [r [dT]].
    constructor; exact (HilbertAbstraction.constant_abstract dA dT dm).
  - destruct H as [dD], H0 as [df], IHh as [dg]. exact (compose dA dD df dg).
  - destruct IHh1 as [df], IHh2 as [dg]. exact (family_application dA df dg).
Qed.

Theorem form_body {n} {Γ : Ctx nat n} {A a M b} :
  Derives Γ A (𝓤 a) -> body Γ A M (𝓤 b) ->
  Derives Γ (Π A M) (𝓤 (Nat.max (S a) b)).
Proof.
  intros [dA] h. destruct (abstract_body (inhabits dA) h) as [family].
  constructor; exact (HilbertAbstraction.product_formation dA family).
Qed.

Theorem moving_family {n} {Γ : Ctx nat n} {A a B f g c}
  (domain : Derives Γ A (𝓤 a)) (fn : Derives Γ f (Π A (Π B (𝓤 c))))
  (arg : Derives Γ g (Π A B)) :
  Derives Γ (Π A (shift f $ v0 $ (shift g $ v0))) (𝓤 (Nat.max (S a) c)).
Proof.
  eapply form_body; [exact domain|]. eapply apply_family with (B:=B);
    eapply (variable_call domain); eassumption.
Qed.

Definition export_body {A a M T} (d : Derives ε A (𝓤 a)) (h : body ε A M T) :
  Search.certificate_for (lam A M) (Π A T) :=
  Search.export _ _ (proj1 (economical_closed_iff _ _) (abstract_body d h)).

Definition export_product {A a M b} (d : Derives ε A (𝓤 a)) (h : body ε A M (𝓤 b)) :
  Search.certificate_for (Π A M) (𝓤 (Nat.max (S a) b)) :=
  Search.export _ _ (proj1 (economical_closed_iff _ _) (form_body d h)).

(** Original typing alone suffices when both trees are applicative expansions
    of the existing catalogue. Conversion is allowed in the input derivation. *)
Definition export_applicative (c t : HilbertApplicative.Code 0)
  (d : @typ nat RankSorts 0 ε (HilbertApplicative.expand c) (HilbertApplicative.expand t)) :
  Search.certificate_for (HilbertApplicative.expand c) (HilbertApplicative.expand t) :=
  Search.export _ _ (proj1 (economical_closed_iff _ _)
    (HilbertApplicativeTyping.native_applicative_judgment
      ContextualHilbert.context_empty c t d)).
Print Assumptions compose.
Print Assumptions family_application.
Print Assumptions moving_family.
Print Assumptions export_body.
Print Assumptions export_product.
Print Assumptions export_applicative.
