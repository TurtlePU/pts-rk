{-# OPTIONS --cubical --safe --guardedness #-}
module FunctionalDependentGraph where

-- Assemble a dependent build from functional graph fibres. Choosing
-- its domain and codomain in stages requires no definitional agreement of
-- the independently supplied membership proofs.
open import PTSPrelude
open import Agda.Primitive using (Level)
open import Cubical.Foundations.HLevels using (hProp)
open import Cubical.Foundations.Prelude using (isProp→PathP)

module Assemble {ℓA ℓB ℓR ℓQ ℓC : Level}
  {A : Set ℓA} {B : A → Set ℓB} {C : Set ℓC}
  (build : (a : A) → B a → C)
  (R : A → hProp ℓR)
  (unique : (a b : A) → fst (R a) → fst (R b) → a ≡ b)
  (chosen : Σ A (λ a → fst (R a)))
  (Q : (a : A) → fst (R a) → B a → Set ℓQ)
  (section : (a : A) (p : fst (R a)) → Σ (B a) (Q a p))
  (unique-fibre : (a : A) (p : fst (R a)) (b c : B a) → Q a p b → Q a p c → b ≡ c) where

  result : C
  result = build (fst chosen) (fst (section (fst chosen) (snd chosen)))

  agrees : (a : A) (p : fst (R a)) (b : B a) → Q a p b → build a b ≡ result
  agrees a p b q = cong (build a)
    (unique-fibre a p b (fst (section a p)) q (snd (section a p)))
    ∙ λ i → build (domain-path i) (fst (section (domain-path i) (membership-path i)))
    where
    domain-path : a ≡ fst chosen
    domain-path = unique a (fst chosen) p (snd chosen)
    membership-path : PathP (λ i → fst (R (domain-path i))) p (snd chosen)
    membership-path = isProp→PathP (λ i → snd (R (domain-path i))) p (snd chosen)
