{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryAnnotatedOpening where

-- Direct source-code opening of canonical bracket images. The parser reads
-- the I1/K3/S5 spine, ignoring its redundant application certificates, and
-- reconstructs ALL FOUR original source children in the S case. There is
-- no native syntax or semantic evaluator in this computation.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
import CombinatoryAnnotatedCode as A
private module T = A.Syntax A.CatalogueAtom
open import Cubical.Data.Unit using (Unit)
private variable n m : Nat

assemble : (a b : Nat) → Maybe (T.Code n) → Maybe (T.Code n)
  → Maybe (T.Code n) → Maybe (T.Code n) → Maybe (T.Code n)
assemble a b (just D) (just E) (just f) (just x) = just (T.application a b D E f x)
assemble a b _ _ _ _ = nothing

unbracket : T.Code n → Maybe (T.Code (suc n))
unbracket (T.application _ _ _ _ (T.atom (A.I1 a)) D) = just (T.var fzero)
unbracket (T.application _ _ _ _
  (T.application _ _ _ _ (T.application _ _ _ _ (T.atom (A.base (A.K a b))) D) E) t) =
    just (T.rename fsuc t)
unbracket (T.application _ _ _ _ (T.application _ _ _ _
  (T.application _ _ _ _ (T.application _ _ _ _
    (T.application _ _ _ _ (T.atom (A.base (A.S a b c))) D) E) F) f) x) =
      assemble b c (unbracket E) (unbracket F) (unbracket f) (unbracket x)
unbracket _ = nothing

extract : Maybe (T.Code (suc n)) → T.Code (suc n)
extract (just t) = t
extract nothing = T.var fzero

open-code : T.Code n → T.Code (suc n)
open-code f = extract (unbracket f)

-- Substitute through all annotation children before the recursive
-- normalization phase. This operation itself performs no normalization.
replace : (Fin m → T.Code n) → T.Code m → T.Code n
replace σ (T.universe i) = T.universe i
replace σ (T.atom h) = T.atom h
replace σ (T.var i) = σ i
replace σ (T.application a b D E f x) = T.application a b
  (replace σ D) (replace σ E) (replace σ f) (replace σ x)

private
  Cases : Set → Nat → Set
  Cases X zero = Unit
  Cases X (suc n) = X → (Fin n → X) → X

  cases : ∀ {X n} → Fin n → Cases X n
  cases fzero z s = z
  cases (fsuc i) z s = s i

single : T.Code n → Fin (suc n) → T.Code n
single x i = cases i x T.var

apply : T.Code n → T.Code n → T.Code n
apply f x = replace (single x) (open-code f)
