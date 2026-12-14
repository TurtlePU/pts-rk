From PTSrk Require Import Syntax Context Reduction Congruence AbstractRewriting.
From PTSrk.Combinatory Require Import IdentityCatalogue ProductCatalogue
  ConstantCatalogue CatalogueHilbert ContextualHilbert HilbertAbstraction
  HilbertFamily HilbertDomainPrograms ContextualSubstitution.

(** Constant types beneath a varying binder, assembled from the existing
    P4/K17/K1/S1 schemes. No abstraction judgment is an input. *)
Module HilbertConstantFamilies.
Import ContextualHilbert HilbertAbstraction HilbertFamily HilbertDomainPrograms.
Local Abbreviation v0 := (var fzero).
Local Abbreviation v1 := (var (fsucc fzero)).

Definition constant_domain {n} {G : Ctx nat n} {E e}
  (dE : Derivation G E (𝓤 e)) d :
  Derivation G (lam (𝓤 d) (lam v0 (shift (shift E))))
    (Π (𝓤 d) (Π v0 (𝓤 e))).
Proof.
  pose (D := derivation_context dE).
  pose (u := context_universe D).
  pose proof (context_scheme D (CatalogueHilbert.Product (ProductCatalogue.P4 d e))) as dB.
  pose proof (context_scheme D (CatalogueHilbert.Constant (ConstantCatalogue.K17 d e e))) as dC.
  change (Derivation G (lam (𝓤 d) (𝓤 e)) (Π (𝓤 d) (𝓤 0))) in dB.
  change (Derivation G (lam (𝓤 d) (lam (𝓤 e) (Π v1 (𝓤 e))))
    (Π (𝓤 d) (Π (𝓤 e) (𝓤 (S d))))) in dC.
  pose (h := application_abstract (u d) dB dC
    (constant_domain3_lambda3 D d e) (constant_abstract (u d) (u e) dE)).
  cbn in h. unfold subst in h. cbn in h.
  eapply h_subject_reduction; [exact h |].
  apply λ_cong_r. eapply rtc_step; [apply step_beta |].
  unfold subst, shift. cbn. autorewrite with syntax. reflexivity.
Defined.

Definition constant_family {n} {G : Ctx nat n} {A B E a b e}
  (dA : Derivation G A (𝓤 a))
  (dB : Derivation G B (Π A (𝓤 b))) (dE : Derivation G E (𝓤 e)) :
  Derivation G (lam A (lam (shift B $ v0) (shift (shift E))))
    (Π A (Π (shift B $ v0) (𝓤 e))).
Proof.
  pose (D := derivation_context dA).
  pose (u := context_universe D).
  pose proof (context_scheme D (CatalogueHilbert.Identity (IdentityCatalogue.I6 b e))) as dF.
  change (Derivation G (IdentityCatalogue.subject (IdentityCatalogue.I6 b e))
    (Π (𝓤 b) (𝓤 (S b)))) in dF.
  assert (Hf : Π (𝓤 b) (shift (@IdentityCatalogue.subject n (IdentityCatalogue.I6 b e)) $ v0)
    ↠ᵝ Π (𝓤 b) (Π v0 (𝓤 e))).
  { apply Π_cong_r, i6_applied_beta. }
  pose (h := postcompose_reduced dA (u b) dF (constant_domain dE b) dB Hf).
  eapply h_type_reduction.
  - eapply h_subject_reduction; [exact h |].
    apply λ_cong_r. unfold shift. cbn.
    eapply rtc_step; [apply step_beta |].
    unfold subst. cbn. autorewrite with syntax.
    replace (replace _ E) with (rename (fun i : Fin n => fsucc (fsucc i)) E).
    + reflexivity.
    + rewrite <- replace_renaming. apply replace_ext. intros i. reflexivity.
  - apply Π_cong_r, i6_applied_beta.
Defined.

Definition constant_product_family {n} {G : Ctx nat n} {A B E a b e}
  (dA : Derivation G A (𝓤 a))
  (dB : Derivation G B (Π A (𝓤 b))) (dE : Derivation G E (𝓤 e)) :
  Derivation G (lam A (Π (shift B $ v0) (shift (shift E))))
    (Π A (𝓤 (Nat.max (S b) e))).
Proof.
  pose (h := dependent_product_family dA dB (constant_family dA dB dE)).
  eapply h_subject_reduction; [exact h |].
  apply λ_cong_r, Π_cong_r, double_shifted_lambda_beta.
Defined.

Definition constant_product_domain {n} {G : Ctx nat n} {E e}
  (dE : Derivation G E (𝓤 e)) d :
  Derivation G (lam (𝓤 d) (Π v0 (shift (shift E))))
    (Π (𝓤 d) (𝓤 (Nat.max (S d) e))).
Proof.
  pose (u := context_universe (derivation_context dE)).
  pose (h := constant_product_family (u d) (identity_abstract (u d)) dE).
  eapply h_subject_reduction; [exact h |].
  apply λ_cong_r, Π_cong_l, shifted_lambda_beta.
Defined.

Definition universe_inhabitant {n} (r : nat) : Term nat n :=
  match r with
  | 0 => 𝓤 0
  | S k => IdentityCatalogue.subject (IdentityCatalogue.I2 k)
  end.

Definition universe_inhabitant_typed {n} {G : Ctx nat n}
  (D : ContextDerivation G) r : Derivation G (universe_inhabitant r) (𝓤 r).
Proof.
  destruct r as [|k].
  - exact (context_universe D 0).
  - exact (context_scheme D (CatalogueHilbert.Identity (IdentityCatalogue.I2 k))).
Defined.

(** If both endpoints ignore a universe-valued variable, it can be removed
    by the explicit inhabitant above. This is not strengthening for arbitrary
    possibly empty types. It is useful for finite uniform-classifier proofs. *)
Definition universe_strengthening {n} {G : Ctx nat n} {M T e}
  (h : Derivation (G & 𝓤 e) (shift M) (shift T)) : Derivation G M T.
Proof.
  destruct (start_lemma h) as [r du].
  pose (d := ContextualSubstitution.derivation_subst h
    (universe_inhabitant_typed (derivation_context du) e)).
  unfold subst in d. rewrite !ContextualSubstitution.replace_shift in d.
  cbn in d. rewrite !replace_var in d.
  exact d.
Defined.

Print Assumptions constant_domain.
Print Assumptions constant_family.
Print Assumptions constant_product_family.
Print Assumptions constant_product_domain.
Print Assumptions universe_inhabitant_typed.
Print Assumptions universe_strengthening.
End HilbertConstantFamilies.
