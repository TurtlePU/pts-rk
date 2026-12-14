{-# OPTIONS --cubical --safe --guardedness #-}
module FunctionalGraphTotality where

-- A functional hProp-valued graph has a proposition of complete outputs.
open import PTSPrelude
open import Agda.Primitive using (Level)
open import Cubical.Foundations.Prelude using (isProp; isProp→PathP)
open import Cubical.Foundations.HLevels using (hProp)
open import Cubical.Data.Sigma using (ΣPathP)

unique-total : ∀ {ℓA ℓR} {A : Set ℓA} (R : A → hProp ℓR)
  → ((a b : A) → fst (R a) → fst (R b) → a ≡ b)
  → isProp (Σ A (λ a → fst (R a)))
unique-total R unique (a , p) (b , q) = ΣPathP
  (unique a b p q , isProp→PathP (λ i → snd (R (unique a b p q i))) p q)
