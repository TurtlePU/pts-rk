{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryContextView where

-- The source context constructors can be observed before native interpretation.
-- Set truncation preserves a set-valued view of the entire last declaration.
open import PTSPrelude
open import Cubical.Data.Maybe using (Maybe; nothing; just; just-inj; ¬nothing≡just; isOfHLevelMaybe)
open import Cubical.Data.Empty using (⊥)
import StrongCombinatory as S

Declaration : Set
Declaration = Σ S.Con (λ Γ → Σ Nat (S.Ty Γ))

Shape : Set
Shape = Maybe Declaration

shape-set : isSet Shape
shape-set = isOfHLevelMaybe zero (isSetΣ S.setCon (λ Γ → isSetΣ isSetℕ (λ r → S.setTy)))

view : S.Con → Shape
view S.empty' = nothing
view (S.ext' {r = r} Γ A) = just (Γ , r , A)
view (S.setCon Γ Δ p q i j) = shape-set (view Γ) (view Δ)
  (λ k → view (p k)) (λ k → view (q k)) i j

extension : ∀ {Γ Δ r s} (A : S.Ty Γ r) (B : S.Ty Δ s)
  → S.ext Γ A ≡ S.ext Δ B → (Γ , r , A) ≡ (Δ , s , B)
extension {Γ} {Δ} {r} {s} A B p = just-inj (Γ , r , A) (Δ , s , B) (cong view p)

empty-extension : ∀ {Γ r} (A : S.Ty Γ r) → S.empty ≡ S.ext Γ A → ⊥
empty-extension A p = ¬nothing≡just (cong view p)

extension-empty : ∀ {Γ r} (A : S.Ty Γ r) → S.ext Γ A ≡ S.empty → ⊥
extension-empty A p = empty-extension A (sym p)

length : S.Con → Nat
length S.empty' = zero
length (S.ext' Γ A) = suc (length Γ)
length (S.setCon Γ Δ p q i j) = isSetℕ (length Γ) (length Δ)
  (λ k → length (p k)) (λ k → length (q k)) i j
