{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryChecked where

-- Irrelevance applies only to the fact that a deterministic check succeeded.
-- The checked value itself remains relevant and is recovered from that check.
open import PTSPrelude
open import Cubical.Data.Maybe using (Maybe; just; nothing)

data Succeeds {A : Set} : Maybe A → Set where
  succeeds : (x : A) → Succeeds (just x)

select : {A : Set} (test : Maybe A) → .(Succeeds test) → A
select (just x) known = x
select nothing ()

witness : {A : Set} {test : Maybe A} → Σ A (λ x → test ≡ just x) → Succeeds test
witness (x , p) = subst Succeeds (sym p) (succeeds x)

history-refl : {A : Set} (test : Maybe A) .(p q : Succeeds test)
  → select test p ≡ select test q
history-refl test p q = refl
