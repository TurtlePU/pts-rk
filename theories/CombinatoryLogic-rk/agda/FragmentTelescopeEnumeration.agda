{-# OPTIONS --cubical --safe --guardedness #-}
module FragmentTelescopeEnumeration where

-- Finite covering lists of the complete context and substitution data.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Nat.Order
open import FragmentFiniteLists
import CombinatoryAnnotatedCode as A
import CombinatoryNormalContextData as Context
import FragmentCodeBounds as Bound
import FragmentCodeEnumeration as CodeEnum
import CombinatoryCodeHeight as Height
private module Code = A.Syntax A.CatalogueAtom
private variable n m g : Nat

telescopes : (n g : Nat) → List (Context.Telescope n)
telescopes zero g = one Context.empty
telescopes (suc n) g = bind (telescopes n g) λ Γ →
  combine (Context.extend Γ) (numbers g) (CodeEnum.codes n g)

covers : (Γ : Context.Telescope n) → Bound.telescope-measure Γ ≤ g → Γ ∈ telescopes n g
covers Context.empty p = here refl
covers {g = g} (Context.extend Γ r D) p = bound _
  (covers Γ (≤-trans (Bound.telescope-parent Γ r D) p))
  (combined (Context.extend Γ)
    (number g r (≤-trans (Bound.telescope-rank Γ r D) p))
    (CodeEnum.covers D (≤-trans (Bound.telescope-declaration Γ r D) p)))

contexts : (g : Nat) → List (Σ Nat Context.Telescope)
contexts g = bind (numbers g) λ n → map (n ,_) (telescopes n g)

context-covers : (Γ : Context.Telescope n) → Bound.telescope-measure Γ ≤ g → (n , Γ) ∈ contexts g
context-covers {n = n} {g = g} Γ p = bound _
  (number g n (≤-trans (Bound.telescope-scope Γ) p)) (mapped (n ,_) (covers Γ p))

images : (m n g : Nat) → List (Fin m → Code.Code n)
images m n g = functions m (CodeEnum.codes n g)

images-cover : (σ : Fin m → Code.Code n) → (∀ i → Bound.measure (σ i) ≤ g) → σ ∈ images m n g
images-cover {m = m} σ p = function m _ σ λ i → CodeEnum.covers (σ i) (p i)

image-measure : (Fin m → Code.Code n) → Nat
image-measure {m = zero} σ = zero
image-measure {m = suc m} σ = max (Bound.measure (σ fzero)) (image-measure (λ i → σ (fsuc i)))

image-bound : (σ : Fin m → Code.Code n) → (∀ i → Bound.measure (σ i) ≤ g) → image-measure σ ≤ g
image-bound {m = zero} σ p = zero-≤
image-bound {m = suc m} σ p = Height.max-least (p fzero) (image-bound (λ i → σ (fsuc i)) (λ i → p (fsuc i)))
