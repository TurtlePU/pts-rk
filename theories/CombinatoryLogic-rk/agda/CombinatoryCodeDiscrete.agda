{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCodeDiscrete where

-- Convert the existing literal comparison into decidable cubical equality.
-- Rejection is justified by reflexivity of that same comparison.
open import PTSPrelude
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Relation.Nullary using (Discrete; yes; no)
import CombinatoryAnnotatedCode as A
import CombinatoryCodeComparison as Compare
import CombinatoryStrictComparison as Strict
private module T = A.Syntax A.CatalogueAtom

private
  present : {X : Set} → Maybe X → Bool
  present (just x) = true
  present nothing = false
  recognizes : {n : Nat} → T.Code n → T.Code n → Bool
  recognizes x y = present (Compare.compare x y)
  recognizes-self : {n : Nat} (x : T.Code n) → recognizes x x ≡ true
  recognizes-self x = cong present (Compare.self x)

discrete : {n : Nat} → Discrete (T.Code n)
discrete x y with Compare.compare x y in e
... | just p = yes (Strict.path p)
... | nothing = no (λ q → false≢true
  (sym (cong present (Strict.path e)) ∙ cong (recognizes x) (sym q) ∙ recognizes-self x))
