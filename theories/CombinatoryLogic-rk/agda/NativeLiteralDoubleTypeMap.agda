{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDoubleTypeMap where

-- A fixed type constructor applied pointwise under A and B.
open import PTSPrelude
open import FiniteSyntax using (fzero)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralDoubleMap as Map
import NativeLiteralDependentComposition as Dep
import NativeLiteralConstantDomain as CD
import NativeTyping as N
import NativeLeibniz as L
import BoundedReduction as R

module Build (a b z e : Nat) (h Z : P.Code zero)
  (hh : N.Typ N.empty (P.expand h) (L.arrow (R.U z) (R.U e)))
  (hZ : N.Typ N.empty (P.expand Z) (Map.input a b (R.U z))) where
  D F : P.Code zero
  D = P.universe z
  F = P.atom (At.P4 z e)
  hF = At.scheme-typed N.empty (At.P4 z e)
  hdep = N.conversion hh (Dep.family-sorted (N.universe z) hF) (CD.beta-rounds 2 refl)
  code = Map.Instance.code a b zero zero D F h Z
  normal = Map.Instance.normal a b zero zero D F h Z
  typed : N.Typ N.empty (P.expand code) (Map.input a b (R.U e))
  typed = N.conversion (Map.Instance.typed a b zero zero D F h Z (N.universe z) hF hdep hZ)
    (N.product (N.universe a) (N.product (L.arrow-sorted (N.lookup-var fzero) (N.universe b)) (N.universe e))) (CD.beta-rounds 4 refl)
  forward : R.Steps (P.expand code) normal
  forward = Map.Instance.forward a b zero zero D F h Z
