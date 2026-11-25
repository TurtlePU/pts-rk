{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentsTyped where

-- The same bounded typed fibres with a fixed ungraded context/type index.
-- This form lets two arguments use different grades without transporting
-- their canonical data through proofs that the context bounds agree.
open import PTSPrelude
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import NativeRanks using (max-left; max-right; max-least)
import PTSNormal as P
import PTSFragments as F
import PTSFragmentMeasure as M
import CumulativeRestriction as R
private variable g h r : Nat
private variable Γ : P.Con
private variable A : P.Ty Γ r

weight : (Γ : P.Con) (A : P.Ty Γ r) → P.TmAt Γ A → Nat
weight Γ A t = max (M.context Γ) (max (M.type A) (M.term t))
Fibre : Nat → (Γ : P.Con) → P.Ty Γ r → Set
Fibre g Γ A = R.Bounded (weight Γ A) g

context-bound : (t : Fibre g Γ A) → M.context Γ ≤ g
context-bound t = ≤-trans (max-left _ _) (R.bound t)
type-bound : (t : Fibre g Γ A) → M.type A ≤ g
type-bound {Γ = Γ} {A = A} t = ≤-trans (max-left (M.type A) (M.term (R.value t)))
  (≤-trans (max-right (M.context Γ) (max (M.type A) (M.term (R.value t)))) (R.bound t))
term-bound : (t : Fibre g Γ A) → M.term (R.value t) ≤ g
term-bound {Γ = Γ} {A = A} t = ≤-trans (max-right (M.type A) (M.term (R.value t)))
  (≤-trans (max-right (M.context Γ) (max (M.type A) (M.term (R.value t)))) (R.bound t))

context : Fibre g Γ A → F.Con g
context {Γ = Γ} t = R.bounded Γ (context-bound t)
type : {Γ : P.Con} {r : Nat} {A : P.Ty Γ r} (t : Fibre g Γ A) → F.Ty (context t) r
type {A = A} t = R.bounded A (type-bound t)
term : (t : Fibre g Γ A) → F.TmAt (context t) (type t)
term t = R.bounded (R.value t) (term-bound t)
value : (t : Fibre g Γ A) → F.Tm (context t)
value t = F.embed {Γ = context t} (type t) (term t)

from-fragment : (Γ : F.Con g) (A : F.Ty Γ r) → F.TmAt Γ A
  → Fibre g (F.readCon Γ) (F.readTy {Γ = Γ} A)
from-fragment Γ A t = R.bounded (F.readAt {Γ = Γ} {A = A} t)
  (max-least (R.bound Γ) (max-least (R.bound A) (R.bound t)))

from-exact : (Γ : F.Con g) (A : F.Ty Γ r) (t : F.TmAt Γ A)
  → term (from-fragment Γ A t) ≡ t
from-exact Γ A t = refl

include : g ≤ h → Fibre g Γ A → Fibre h Γ A
include p (R.bounded t q) = R.bounded t (≤-trans q p)
include-value : (p : g ≤ h) (t : Fibre g Γ A)
  → R.value (include p t) ≡ R.value t
include-value p t = refl
include-context : (p : g ≤ h) (t : Fibre g Γ A)
  → context (include p t) ≡ F.includeCon p (context t)
include-context p t = refl
