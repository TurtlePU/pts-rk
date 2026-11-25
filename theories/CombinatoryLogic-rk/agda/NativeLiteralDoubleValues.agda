{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDoubleValues where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralDoubleVaryingValue as V
import NativeLiteralDoubleVaryingAlgebra as A
import NativeLiteralSProductMetadata as M
import NativeTyping as N
import NativeSubstitution as Sub
import NativeConfluence as Conf
import BoundedReduction as R

open V public using (values)
Γ : Nat → Nat → N.Context 2
Γ a b = N.extend (N.extend N.empty (R.U a)) (R.pi (R.var fzero) (R.U b))
at₂-typed : ∀ {a b z Z} → N.Typ N.empty Z (M.sort₂ a b z)
  → N.Typ (Γ a b) (A.at₂ Z) (R.U z)
at₂-typed h = N.application (N.application (Sub.weakening (Sub.weakening h))
  (N.lookup-var (fsuc fzero))) (N.lookup-var fzero)
values-sorted : ∀ {a b z Z} → N.Typ N.empty Z (M.sort₂ a b z)
  → N.Typ N.empty (values a b Z) (R.U (max 1 (max (suc (suc a)) z)))
values-sorted h = N.product (N.universe _)
  (N.product (N.product (N.lookup-var fzero) (N.universe _)) (at₂-typed h))
values-steps : (a b : Nat) {Z Z′ : N.Term zero} → R.Steps Z Z′
  → R.Steps (values a b Z) (values a b Z′)
values-steps a b p = R.steps-pi R.done (R.steps-pi R.done (V.at₂-steps p))
retarget : ∀ {a b z Z Z′ v} → N.Typ N.empty Z (M.sort₂ a b z)
  → R.Steps Z Z′ → N.Typ N.empty v (values a b Z′)
  → N.Typ N.empty v (values a b Z)
retarget {a} {b} hZ p hv = N.conversion hv (values-sorted hZ)
  (N.beta-sym (Conf.steps-beta (values-steps a b p)))
