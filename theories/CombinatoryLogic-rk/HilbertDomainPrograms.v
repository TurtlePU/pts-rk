From Stdlib Require Import Arith.PeanoNat.
From PTSrk Require Import Syntax Context Reduction Congruence AbstractRewriting.
From PTSrk.Combinatory Require Import Core ProductCatalogue IdentityCatalogue
  CatalogueHilbert ContextualHilbert HilbertAbstraction HilbertFamily
  HilbertApplicative.

(** Derived domain-prefix programs, using the literal existing catalogue.
    These are finite symbolic templates, not new atoms or typing rules. *)
Module HilbertDomainPrograms.
Import ContextualHilbert HilbertAbstraction HilbertFamily.
Local Abbreviation v0 := (var fzero).
Local Abbreviation v1 := (var (fsucc fzero)).

Local Ltac normalize_data d :=
  cbn in d; unfold subst, shift in d; cbn in d;
  autorewrite with syntax in d; cbn in d;
  repeat rewrite replace_renaming in d.

Local Ltac head_beta :=
  first [apply step_beta | apply step_app_left; head_beta].
Local Ltac compute_head :=
  eapply rtc_step; [head_beta | cbn; unfold shift, subst; cbn;
    autorewrite with syntax].

(** I1 and I7 have the same second domain. *)
Definition identity_domain_lambda {n} {G : Ctx nat n}
  (D : ContextDerivation G) a :
  Derivation G (lam (𝓤 a) v0) (Π (𝓤 a) (𝓤 a)) :=
  identity_abstract (context_universe D a).

Definition identity_domain_product {n} {G : Ctx nat n}
  (D : ContextDerivation G) a :
  Derivation G (Π (𝓤 a) v0) (𝓤 (Nat.max 1 a)) :=
  product_formation (context_universe D a) (identity_domain_lambda D a).

(** The third K domain, exposed at both preceding binders. *)
Definition constant_domain2_lambda2 {n} {G : Ctx nat n}
  (D : ContextDerivation G) a b :
  Derivation G (lam (𝓤 a) (lam (𝓤 b) v1))
    (Π (𝓤 a) (Π (𝓤 b) (𝓤 a))).
Proof.
  pose (h := h_apply (constant_atom D 0 0) (context_universe D a)).
  normalize_data h.
  pose (k := h_apply h (context_universe D b)). normalize_data k.
  eapply h_subject_reduction; [exact k |].
  unfold Core.constant_simple. do 2 compute_head. reflexivity.
Defined.

Definition constant_domain2_lambda1 {n} {G : Ctx nat n}
  (D : ContextDerivation G) a b :
  Derivation G (lam (𝓤 a) (Π (𝓤 b) v1))
    (Π (𝓤 a) (𝓤 (Nat.max 1 a))).
Proof.
  pose (u := context_universe D).
  pose (dF := h_apply (product_atom D 0 a) (u b)). normalize_data dF.
  pose (h := postcompose_constant (u a)
    (constant_family_sort (u b) a) (u (Nat.max 1 a)) dF
    (constant_domain2_lambda2 D a b)).
  eapply h_subject_reduction; [exact h |].
  apply λ_cong_r.
  change (@Core.product (S n) 0 a $ 𝓤 b $
    (shift (lam (𝓤 a) (lam (𝓤 b) v1)) $ v0) ↠ᵝ Π (𝓤 b) v1).
  transitivity (@Core.product (S n) 0 a $ 𝓤 b $ lam (𝓤 b) v1).
  - apply app_cong_r, shifted_lambda_beta.
  - transitivity (Π (𝓤 b) (shift (lam (𝓤 b) v1) $ v0) : Term nat (S n)).
    + apply Core.product_beta.
    + apply Π_cong_r, shifted_lambda_beta.
Defined.

Definition constant_domain2_product {n} {G : Ctx nat n}
  (D : ContextDerivation G) a b :
  Derivation G (Π (𝓤 a) (Π (𝓤 b) v1))
    (𝓤 (Nat.max 1 (Nat.max 1 a))) :=
  product_formation (context_universe D a) (constant_domain2_lambda1 D a b).

(** The fourth K domain, exposed at all three preceding binders. *)
Definition constant_domain3_lambda3 {n} {G : Ctx nat n}
  (D : ContextDerivation G) a b :
  Derivation G (lam (𝓤 a) (lam (𝓤 b) (lam v1 v1)))
    (Π (𝓤 a) (Π (𝓤 b) (Π v1 (𝓤 b)))).
Proof.
  pose (h := h_apply (constant_atom D 0 a) (context_universe D b)).
  normalize_data h.
  eapply h_subject_reduction; [exact h |].
  unfold Core.constant_simple. compute_head. reflexivity.
Defined.

Print Assumptions identity_domain_lambda.
Print Assumptions identity_domain_product.
Print Assumptions constant_domain2_lambda2.
Print Assumptions constant_domain2_lambda1.
Print Assumptions constant_domain2_product.
Print Assumptions constant_domain3_lambda3.
End HilbertDomainPrograms.
