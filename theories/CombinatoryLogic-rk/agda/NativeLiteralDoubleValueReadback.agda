{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDoubleValueReadback where

open import PTSPrelude
import NativeLiteralPrograms as P
import NativeLiteralDoubleVaryingValue as Value
import NativeLiteralDoubleVaryingAlgebra as Algebra
import NativeLiteralSProductMetadata as Meta
import NativeTyping as N
import BoundedReduction as R

module Build (a b z t : Nat) (Z D v : P.Code zero)
  (hZ : N.Typ N.empty (P.expand Z) (Meta.sort₂ a b z))
  (hD : N.Typ N.empty (P.expand D) (Meta.sort₂ a b t))
  (hv : N.Typ N.empty (P.expand v) (Value.values a b (P.expand Z))) where
  code : P.Code zero
  code = Value.Build.code a b z t Z D v hZ hD hv
  forward : {target : N.Term zero}
    → R.Steps (Algebra.Shape.normal a b z t (P.expand D) (P.expand v)) target
    → R.Steps (P.expand code) target
  forward p = R.steps-trans (Value.Build.forward a b z t Z D v hZ hD hv) p
  typed : {target T : N.Term zero}
    → N.Typ N.empty target T
    → R.Steps (Algebra.Shape.normal a b z t (P.expand D) (P.expand v)) target
    → N.Typ N.empty (P.expand code) T
  typed ht p = P.retype-forward {t = code} N.wf-empty
    (_ , Value.Build.typed a b z t Z D v hZ hD hv) ht (forward p)
