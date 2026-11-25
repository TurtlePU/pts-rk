{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryFiniteChecking where

open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
import CombinatoryCanonicalDecision as Success
import CatalogueStages as Stage
private variable n : Nat

private
  assemble : {P : Fin (suc n) → Set}
    → Maybe (P fzero) → Maybe (∀ i → P (fsuc i)) → Maybe (∀ i → P i)
  assemble nothing tail = nothing
  assemble (just head) nothing = nothing
  assemble {P = P} (just head) (just tail) = just (λ i → Stage.fin-cases P i head tail)

all : {n : Nat} {P : Fin n → Set} → (∀ i → Maybe (P i)) → Maybe (∀ i → P i)
all {zero} test = just (λ ())
all {suc n} test = assemble (test fzero) (all (λ i → test (fsuc i)))

complete : {n : Nat} {P : Fin n → Set} (test : ∀ i → Maybe (P i))
  → (∀ i → Success.Succeeds (test i)) → Success.Succeeds (all test)
complete {zero} test known = (λ ()) , refl
complete {suc n} {P} test known with known fzero | complete (λ i → test (fsuc i)) (λ i → known (fsuc i))
... | head , hp | tail , tp = (λ i → Stage.fin-cases P i head tail) , cong₂ assemble hp tp
