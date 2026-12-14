{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSProductFunction where

-- The actual product constructor lifted under the A, B and x binders.
open import PTSPrelude
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralPolymorphicDependentMap as Map
import NativeLiteralDependentComposition as Dep
import NativeLiteralConstantDomain as CD
import NativeTyping as N
import BoundedReduction as R

module Build (a b c : Nat) where
  r = max (suc b) c
  F h : P.Code zero
  F = P.atom (At.P3 b c r)
  h = P.atom (At.P1 b c)
  code = Map.Instance.code a b (suc (suc b)) F h
  classifier = Map.Instance.classifier a b (suc (suc b)) F h
  normal = Map.Instance.normal a b (suc (suc b)) F h
  typed : N.Typ N.empty (P.expand code) classifier
  typed = Map.Instance.typed a b (suc (suc b)) F h
    (At.scheme-typed N.empty (At.P3 b c r))
    (N.conversion (At.scheme-typed N.empty (At.P1 b c))
      (Dep.family-sorted (N.universe b) (At.scheme-typed N.empty (At.P3 b c r)))
      (CD.beta-rounds 2 refl))
  forward : R.Steps (P.expand code) normal
  forward = Map.Instance.forward a b (suc (suc b)) F h
