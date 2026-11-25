{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryLiteralEquality where

-- Pure finite algebraic equality for the strong source. No native syntax,
-- typing, normalization theorem, or arbitrary family of laws is a premise.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import CombinatoryLiteralPatterns
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryCanonicalCatalogue as Catalogue
private variable m n : Nat

replace : (Fin m → Code n) → Code m → Code n
replace σ (universe i) = universe i
replace σ (atom h) = atom h
replace σ (var i) = σ i
replace σ (f · x) = replace σ f · replace σ x

single : Code n → Fin (suc n) → Code n
single x i = St.fin-cases (λ _ → Code _) i x var

infix 10 _≈_
data _≈_ : {n : Nat} → Code n → Code n → Set where
  refl≈ : ∀ {t : Code n} → t ≈ t
  sym≈ : ∀ {t u : Code n} → t ≈ u → u ≈ t
  trans≈ : ∀ {t u v : Code n} → t ≈ u → u ≈ v → t ≈ v
  application : ∀ {f g x y : Code n} → f ≈ g → x ≈ y → f · x ≈ g · y
  beta-I : (a : Nat) (D x : Code n) → atom (A.I1 a) · D · x ≈ x
  beta-K : (a b : Nat) (D E x y : Code n) → atom (A.base (A.K a b)) · D · E · x · y ≈ x
  beta-S : (a b c : Nat) (D E F f g x : Code n)
    → atom (A.base (A.S a b c)) · D · E · F · f · g · x ≈ f · x · (g · x)
  beta-I7 : (a b : Nat) (D x : Code n) → atom (A.I7 a b) · D · x ≈ universe b
  image : ∀ {D E f g : Code n} {b c : Code (suc n)}
    → Image D f b → Image E g c → D ≈ E → b ≈ c → f ≈ g
  product : ∀ {D E f g : Code n} {b c : Code (suc n)} (a r a′ r′ : Nat)
    → Image D f b → Image E g c → D ≈ E → b ≈ c
    → atom (A.base (A.P a r)) · D · f ≈ atom (A.base (A.P a′ r′)) · E · g
  beta-image : ∀ {D f : Code n} {b : Code (suc n)} → Image D f b → (x : Code n)
    → f · x ≈ replace (single x) b
  reconstruction : (h : A.CatalogueAtom)
    → atom {n} h ≈ rename (λ ()) (erase (Catalogue.canonical h))
  substitution : ∀ {t u : Code m} (σ τ : Fin m → Code n)
    → t ≈ u → (∀ i → σ i ≈ τ i) → replace σ t ≈ replace τ u
