{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedClassifier where

-- Computed classifier on the actual243-rule term quotient. The two finite
-- classifier rules supply formation and equality preservation; projecting
-- data alone would not establish a quotient map.
open import PTSPrelude
import Cubical.HITs.SetQuotients as Q
import CombinatoryDataTree as D
import CombinatoryDelayedQuotients as S
import CombinatoryDelayedFormationRules as Rules
open import CombinatoryImageRules using (lookup; []; _∷_; one)
module Presentation = S.With Rules.new-schemas
open Presentation

payload : (Γ : D.Tree) → S.Data (S.terms Γ) → S.Data (S.types Γ)
payload Γ (t , a , A) = a , A

represented : (Γ : D.Tree) → Represented (S.terms Γ) → Represented (S.types Γ)
represented Γ ((t , a , A) , p) = (a , A) , Rules.run-classifier-formation
  (lookup (Γ ∷ t ∷ a ∷ A ∷ [])) (one p)
respects : (Γ : D.Tree) (x y : Represented (S.terms Γ)) → Related (S.terms Γ) x y
  → Related (S.types Γ) (represented Γ x) (represented Γ y)
respects Γ ((t , a , A) , p) ((u , b , B) , q) e = Rules.run-classifier-equality
  (lookup (Γ ∷ t ∷ a ∷ A ∷ u ∷ b ∷ B ∷ [])) (one e)

classifier : (Γ : D.Tree) → Carrier (S.terms Γ) → Carrier (S.types Γ)
classifier Γ = Q.rec Q.squash/ (λ x → class {S.types Γ} (represented Γ x))
  (λ x y e → path {S.types Γ} (represented Γ x) (represented Γ y) (respects Γ x y e))
computes : (Γ : D.Tree) (x : Represented (S.terms Γ))
  → classifier Γ (class {S.terms Γ} x) ≡ class {S.types Γ} (represented Γ x)
computes Γ x = refl

data-computes : (Γ : D.Tree) (x : Represented (S.terms Γ))
  → fst (represented Γ x) ≡ payload Γ (fst x)
data-computes Γ ((t , a , A) , p) = refl

context-natural : (Γ Δ : D.Tree) (e : Certificate (S.equation S.contexts Γ Δ))
  → (λ x → classifier Δ (transport-term Γ Δ e x))
    ≡ (λ x → transport-type Γ Δ e (classifier Γ x))
context-natural Γ Δ e = Eliminate.unique (S.terms Γ) Q.squash/ _ _
  (λ { ((t , a , A) , p) → history (S.types Δ) (a , A)
    (snd (represented Δ (term-context Γ Δ e ((t , a , A) , p))))
    (snd (type-context Γ Δ e (represented Γ ((t , a , A) , p)))) })
