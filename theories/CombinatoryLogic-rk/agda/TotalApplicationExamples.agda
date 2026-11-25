{-# OPTIONS --cubical --safe --guardedness #-}
module TotalApplicationExamples where
open import PTSPrelude
import BoundedReduction as Raw
import NormalizedNaturalModel as M
import NormalizedInference as I
import NormalizedTotalApplication as Total

-- A genuinely valid original application computes without a supplied
-- application annotation or typing witness at the point operation.
identity-universe : (r : Nat)
  → I.body (Total.apply {M.ε} I.identity (M.univ {M.ε} r)) ≡ Raw.U r
identity-universe r = refl

-- Invalid application is outside the guarded source interface, but the
-- target operation is total and has an explicitly specified native value.
invalid-universes : (r s : Nat)
  → I.body (Total.apply {M.ε} (M.univ {M.ε} r) (M.univ {M.ε} s)) ≡ Raw.U zero
invalid-universes r s = refl
