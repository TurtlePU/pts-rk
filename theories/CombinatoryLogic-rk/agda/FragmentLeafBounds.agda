{-# OPTIONS --cubical --safe --guardedness #-}
module FragmentLeafBounds where

open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Nat using (_+_; _·_)
open import Cubical.Data.Nat.Order
import CatalogueStages as Stage
import CatalogueRankBounds as Rank
import CombinatoryAnnotatedCode as A
import CombinatoryNormalContextData as Context
import CombinatoryCodePayload as Payload
import CombinatoryCodeLevels as Levels
import CombinatoryFullMeasure as Full
import CombinatoryCodeHeight as Height
import FragmentCodeBounds as Bound
import FragmentTelescopeEnumeration as Tel
open import FiniteBounds using (product-monotone)
private module Code = A.Syntax A.CatalogueAtom
private variable n m g : Nat

universe-bound : (i : Nat) → i ≤ g → Bound.measure {n} (Code.universe i) ≤ suc (suc g)
universe-bound i p = suc-≤-suc (suc-≤-suc p)

variable-bound : (i : Fin n) → Bound.measure (Code.var i) ≤ suc n
variable-bound i = suc-≤-suc (Rank.index-bound i)

identity-bound : Tel.image-measure (Code.var {n}) ≤ suc n
identity-bound = Tel.image-bound Code.var variable-bound

projection-bound : Tel.image-measure (λ (i : Fin n) → Code.var (fsuc i)) ≤ suc (suc n)
projection-bound = Tel.image-bound _ λ i → suc-≤-suc (variable-bound i)

extension-bound : (Γ : Context.Telescope n) (r : Nat) (D : Code.Code n)
  → Bound.telescope-measure Γ ≤ g → r ≤ g → Bound.measure D ≤ g
  → Bound.telescope-measure (Context.extend Γ r D) ≤ suc g
extension-bound Γ r D pΓ pr pD = suc-≤-suc (Height.max-least pΓ (Height.max-least pr pD))

rename-grade : Nat → Nat → Nat
rename-grade g m = Payload.node-bound g m · g

rename-bound : (ρ : Fin n → Fin m) (t : Code.Code n) → Bound.measure t ≤ g
  → Bound.measure (Code.rename ρ t) ≤ rename-grade g m
rename-bound {m = m} {g = g} ρ t p = ≤-trans
  (Payload.size-bound (Code.rename ρ t)
    (Levels.rename-levels ρ t (Levels.levels-monotone t p (Bound.levels-bounded t))))
  (product-monotone {a = Payload.node-bound g m} {b = Payload.node-bound g m} ≤-refl
    (subst (_≤ g) (sym (Full.rename-size ρ t)) (≤-trans (Bound.size-bounded t) p)))

snoc : (Fin m → Code.Code n) → Code.Code n → Fin (suc m) → Code.Code n
snoc σ x i = Stage.fin-cases (λ _ → Code.Code _) i x σ

pair-bound : (σ : Fin m → Code.Code n) (x : Code.Code n)
  → Tel.image-measure σ ≤ g → Bound.measure x ≤ g → Tel.image-measure (snoc σ x) ≤ g
pair-bound σ x pσ px = Height.max-least px pσ

first-bound : (σ : Fin (suc m) → Code.Code n)
  → Tel.image-measure (λ i → σ (fsuc i)) ≤ Tel.image-measure σ
first-bound σ = Height.max-right _ _

last-bound : (σ : Fin (suc m) → Code.Code n) → Bound.measure (σ fzero) ≤ Tel.image-measure σ
last-bound σ = Height.max-left _ _
