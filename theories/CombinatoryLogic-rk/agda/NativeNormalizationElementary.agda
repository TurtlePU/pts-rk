{-# OPTIONS --cubical --safe --guardedness #-}
module NativeNormalizationElementary where

open import PTSPrelude
open import ElementaryBounds
import FiniteBounds as Bound
import RawNormalizationCost as Cost

-- Explicit finite expression witnesses, with no input-dependent iteration.
raised : Nat → Function → Function
raised d f = certified (λ n → Bound.tower d (value f n)) (tower d (expression f))
  (λ n → tower-eval d (expression f) n ∙ cong (Bound.tower d) (agrees f n))

step : Function → Function
step f = change exact (λ n → Cost.step-cost (value f n)) (λ _ → refl)
  where
  p = exponential 1 f
  lifted = literal 1 ⊕ p ⊗ (literal 1 ⊕ p)
  contract = literal 1 ⊕ p ⊗ (literal 1 ⊕ p ⊗ lifted)
  exact = f ⊗ (literal 2 ⊗ contract)

rounds : Nat → Function → Function
rounds d f = change (literal (suc d) ⊗ (literal 1 ⊕ step (raised d f)))
  (λ n → Cost.rounds-budget d (value f n)) (λ _ → refl)
