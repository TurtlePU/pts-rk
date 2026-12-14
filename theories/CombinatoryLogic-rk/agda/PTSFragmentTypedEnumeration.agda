{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentTypedEnumeration where

-- Fixed original context/type indices do not need to fit the grade in
-- advance. If either bound fails, the typed fibre is empty, hence Fin 0.
open import PTSPrelude
open import Cubical.Data.Nat.Order using (_≤_; ≤Dec)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Relation.Nullary using (yes; no)
open import FiniteSubtypeEnumeration using (Enumeration; cardinality; decode; encode; decode-encode; encode-decode)
import FiniteSubtypeEnumeration as Finite
import PTSNormal as P
import PTSFragments as F
import PTSFragmentsTyped as Typed
import PTSFragmentMeasure as M
import PTSFragmentFibre as Fibre
import CumulativeRestriction as R

private
  empty : {X : Set} → (X → ⊥) → Enumeration X
  empty not = Finite.enumeration zero (λ ()) (λ x → Empty.rec (not x))
    (λ x → Empty.rec (not x)) (λ ())

module At {r : Nat} (g : Nat) (Γ : P.Con) (A : P.Ty Γ r) where
  module Fits (context-fit : M.context Γ ≤ g) (type-fit : M.type A ≤ g) where
    boundedΓ : F.Con g
    boundedΓ = R.bounded Γ context-fit
    boundedA : F.Ty boundedΓ r
    boundedA = R.bounded A type-fit
    old : Enumeration (F.TmAt boundedΓ boundedA)
    old = Fibre.At.enumeration boundedΓ boundedA
    forward : F.TmAt boundedΓ boundedA → Typed.Fibre g Γ A
    forward = Typed.from-fragment boundedΓ boundedA
    backward : Typed.Fibre g Γ A → F.TmAt boundedΓ boundedA
    backward t = R.bounded (R.value t) (Typed.term-bound t)
    forward-backward : (t : Typed.Fibre g Γ A) → forward (backward t) ≡ t
    forward-backward t = refl
    backward-forward : (t : F.TmAt boundedΓ boundedA) → backward (forward t) ≡ t
    backward-forward t = refl
    enumeration : Enumeration (Typed.Fibre g Γ A)
    enumeration = Finite.enumeration (cardinality old)
      (λ i → forward (decode old i)) (λ t → encode old (backward t))
      (λ t → cong forward (decode-encode old (backward t)) ∙ forward-backward t)
      (λ i → cong (encode old) (backward-forward (decode old i)) ∙ encode-decode old i)

  enumeration : Enumeration (Typed.Fibre g Γ A)
  enumeration with ≤Dec (M.context Γ) g | ≤Dec (M.type A) g
  ... | no not | _ = empty (λ t → not (Typed.context-bound t))
  ... | yes p | no not = empty (λ t → not (Typed.type-bound t))
  ... | yes p | yes q = Fits.enumeration p q
