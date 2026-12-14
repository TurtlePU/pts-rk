{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatorySourceEquality where

-- An independent stronger source relation. It preserves the existing weak
-- QIIRT and runtime relation. Reconstruction ranges only over the fixed finite
-- catalogue, and abstraction congruence requires literal I/K/S images.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import DependentBracketImages
import DependentStrongEquality as Base
import DependentCombinatoryMachine as Machine
import CombinatoryAnnotatedCode as A
import CombinatoryCanonicalCatalogue as Catalogue
import CombinatoryRawBracket as Raw
private variable m n : Nat

infix 10 _≈_
data _≈_ : {n : Nat} → Code n → Code n → Set where
  basic : ∀ {t u : Code n} → Base._≈_ t u → t ≈ u
  refl≈ : ∀ {t : Code n} → t ≈ t
  sym≈ : ∀ {t u : Code n} → t ≈ u → u ≈ t
  trans≈ : ∀ {t u v : Code n} → t ≈ u → u ≈ v → t ≈ v
  application : ∀ {f g x y : Code n} → f ≈ g → x ≈ y → f · x ≈ g · y
  image : ∀ {D E f g : Code n} {b c : Code (suc n)}
    → Image D f b → Image E g c → D ≈ E → b ≈ c → f ≈ g
  product : ∀ {D E f g : Code n} {b c : Code (suc n)} (a r a′ r′ : Nat)
    → Image D f b → Image E g c → D ≈ E → b ≈ c
    → atom (Machine.p a r) · D · f ≈ atom (Machine.p a′ r′) · E · g
  reconstruction : (h : A.CatalogueAtom)
    → Raw.atom-code {n} h ≈ rename (λ ()) (Raw.erase (Catalogue.canonical h))
  substitution : ∀ {t u : Code m} (σ τ : Fin m → Code n)
    → t ≈ u → (∀ i → σ i ≈ τ i) → replace σ t ≈ replace τ u
