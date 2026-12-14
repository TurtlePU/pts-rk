{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDoubleProductInput where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralDoubleProductAlgebra as Algebra
import NativeLiteralDoubleVaryingValue as Value
import NativeLiteralDoubleValues as Values
import NativeLiteralSProductMetadata as Meta
import NativeTyping as N
import NativeConfluence as Conf
import BoundedReduction as R

input : Nat → Nat → Nat → Nat → N.Term zero → N.Term zero
input = Algebra.Shape.g-source
input-sorted : ∀ {a b d e D} → N.Typ N.empty D (Meta.sort₂ a b d)
  → N.Typ N.empty (input a b d e D) (R.U (max 1 (max (suc (suc a)) (suc d))))
input-sorted {e = e} hD = N.product (N.universe _)
  (N.product (N.product (N.lookup-var fzero) (N.universe _))
    (N.product (Values.at₂-typed hD) (N.universe e)))
input-steps : (a b d e : Nat) {D D′ : N.Term zero}
  → R.Steps D D′ → R.Steps (input a b d e D) (input a b d e D′)
input-steps a b d e p = R.steps-pi R.done (R.steps-pi R.done (R.steps-pi (Value.at₂-steps p) R.done))
retarget : ∀ {a b d e D D′ F} → N.Typ N.empty D (Meta.sort₂ a b d)
  → R.Steps D D′ → N.Typ N.empty F (input a b d e D′)
  → N.Typ N.empty F (input a b d e D)
retarget {a} {b} {d} {e} hD p hF = N.conversion hF (input-sorted hD)
  (N.beta-sym (Conf.steps-beta (input-steps a b d e p)))
