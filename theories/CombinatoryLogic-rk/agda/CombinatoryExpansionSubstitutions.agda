{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryExpansionSubstitutions where

-- Finite substitution certificates from their actual component derivations.
-- All typing below is the independent six-rule certificate grammar. The
-- small binder-aware algebra is proved structurally, with no native judgment.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
open import BoundedReduction
import CombinatoryExpansionTyping as E
private variable l m n : Nat

replace-cong : (σ τ : Fin m → E.Shape n) → ((i : Fin m) → σ i ≡ τ i)
  → (t : E.Shape m) → replace σ t ≡ replace τ t
replace-cong σ τ p (U r) = refl
replace-cong σ τ p (var i) = p i
replace-cong σ τ p (pi A B) = cong₂ pi (replace-cong σ τ p A)
  (replace-cong (liftSubstitution σ) (liftSubstitution τ)
    (λ i → caseFin-rel _≡_ i (var fzero) (λ j → shift (σ j))
      (var fzero) (λ j → shift (τ j)) refl (λ j → cong shift (p j))) B)
replace-cong σ τ p (lam A b) = cong₂ lam (replace-cong σ τ p A)
  (replace-cong (liftSubstitution σ) (liftSubstitution τ)
    (λ i → caseFin-rel _≡_ i (var fzero) (λ j → shift (σ j))
      (var fzero) (λ j → shift (τ j)) refl (λ j → cong shift (p j))) b)
replace-cong σ τ p (app f x) = cong₂ app (replace-cong σ τ p f) (replace-cong σ τ p x)

replace-rename : (ρ : Fin l → Fin m) (σ : Fin m → E.Shape n) (t : E.Shape l)
  → replace σ (rename ρ t) ≡ replace (λ i → σ (ρ i)) t
replace-rename ρ σ (U r) = refl
replace-rename ρ σ (var i) = refl
replace-rename ρ σ (pi A B) = cong₂ pi (replace-rename ρ σ A)
  (replace-rename (liftRenaming ρ) (liftSubstitution σ) B
    ∙ replace-cong _ _ (λ i → St.fin-cases (λ i → liftSubstitution σ (liftRenaming ρ i)
      ≡ liftSubstitution (λ j → σ (ρ j)) i) i refl (λ j → refl)) B)
replace-rename ρ σ (lam A b) = cong₂ lam (replace-rename ρ σ A)
  (replace-rename (liftRenaming ρ) (liftSubstitution σ) b
    ∙ replace-cong _ _ (λ i → St.fin-cases (λ i → liftSubstitution σ (liftRenaming ρ i)
      ≡ liftSubstitution (λ j → σ (ρ j)) i) i refl (λ j → refl)) b)
replace-rename ρ σ (app f x) = cong₂ app (replace-rename ρ σ f) (replace-rename ρ σ x)

replace-id : (t : E.Shape n) → replace var t ≡ t
replace-id (U r) = refl
replace-id (var i) = refl
replace-id (pi A B) = cong₂ pi (replace-id A)
  (replace-cong _ var (λ i → St.fin-cases (λ i → liftSubstitution var i ≡ var i)
    i refl (λ j → refl)) B ∙ replace-id B)
replace-id (lam A b) = cong₂ lam (replace-id A)
  (replace-cong _ var (λ i → St.fin-cases (λ i → liftSubstitution var i ≡ var i)
    i refl (λ j → refl)) b ∙ replace-id b)
replace-id (app f x) = cong₂ app (replace-id f) (replace-id x)

images : (m : Nat) → (Fin m → E.Shape n) → E.Images n m
images zero σ = E.nil
images (suc m) σ = E.cons (σ fzero) (images m (λ i → σ (fsuc i)))
lookup : (m : Nat) (σ : Fin m → E.Shape n) (i : Fin m) → E.at (images m σ) i ≡ σ i
lookup zero σ ()
lookup (suc m) σ i = St.fin-cases (λ i → E.at (images (suc m) σ) i ≡ σ i)
  i refl (lookup m (λ j → σ (fsuc j)))

Pointwise : E.Context n → E.Context m → (Fin m → E.Shape n) → Set
Pointwise Γ Δ σ = (i : Fin _) → E.Typing Γ (σ i) (replace σ (E.lookup Δ i))

certify : {Γ : E.Context n} (Δ : E.Context m) (σ : Fin m → E.Shape n)
  → Pointwise Γ Δ σ → E.Substitution Γ Δ (images m σ)
certify E.empty σ p = E.nil
certify {Γ = Γ} (E.extend {n = m} Δ A) σ p = E.cons
  (certify Δ (λ i → σ (fsuc i))
    (λ i → subst (E.Typing Γ (σ (fsuc i))) (replace-rename fsuc σ (E.lookup Δ i)) (p (fsuc i))))
  (subst (E.Typing Γ (σ fzero))
    (replace-rename fsuc σ A
      ∙ replace-cong (λ i → σ (fsuc i)) (E.at (images m (λ i → σ (fsuc i))))
        (λ i → sym (lookup m (λ j → σ (fsuc j)) i)) A) (p fzero))

identity : (Γ : E.Context n) → E.Substitution Γ Γ (images n var)
identity Γ = certify Γ var
  (λ i → subst (E.Typing Γ (var i)) (sym (replace-id (E.lookup Γ i))) (E.free i))
