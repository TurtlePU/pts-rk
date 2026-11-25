{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDoubleKPrefix where

-- The fixed K prefixes mapped over an independently typed two-binder family.
open import PTSPrelude
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralDoubleMap as Map
import NativeLiteralDependentComposition as Dep
import NativeLiteralConstantDomain as CD
import NativeLiteralSProductMetadata as Meta
import NativeTyping as N
import NativeLeibniz as L
import BoundedReduction as R

data Prefix : Set where
  k1 k4 k5 : Prefix
  k14 k17 k18 : Nat → Prefix

module Indices (z t : Nat) where
  r4 = suc (max z t)
  r5 = max (suc t) z
  head family : Prefix → At.Label
  head k1 = At.K1 z t
  head k4 = At.K4 z t
  head k5 = At.K5 z t
  head (k14 q) = At.K14 z t q
  head (k17 q) = At.K17 z t q
  head (k18 q) = At.K18 z t q
  family k1 = At.K3 z t
  family k4 = At.K13 z t r4
  family k5 = At.K16 z t r5
  family (k14 q) = At.K13 z t zero
  family (k17 q) = At.K13 z t (suc z)
  family (k18 q) = At.K16 z t zero
  rank : Prefix → Nat
  rank k1 = r4
  rank k4 = 1
  rank k5 = suc z
  rank (k14 q) = 1
  rank (k17 q) = 1
  rank (k18 q) = suc z
  family-typed : (tag : Prefix) → N.Typ N.empty (At.subject (family tag)) (L.arrow (R.U z) (R.U (rank tag)))
  family-typed k1 = At.scheme-typed N.empty (At.K3 z t)
  family-typed k4 = At.scheme-typed N.empty (At.K13 z t r4)
  family-typed k5 = At.scheme-typed N.empty (At.K16 z t r5)
  family-typed (k14 q) = At.scheme-typed N.empty (At.K13 z t zero)
  family-typed (k17 q) = At.scheme-typed N.empty (At.K13 z t (suc z))
  family-typed (k18 q) = At.scheme-typed N.empty (At.K16 z t zero)
  head-typed : (tag : Prefix) → N.Typ N.empty (At.subject (head tag)) (Dep.family (R.U z) (At.subject (family tag)))
  head-typed k1 = N.conversion (At.scheme-typed N.empty (At.K1 z t))
    (Dep.family-sorted (N.universe z) (family-typed k1)) (CD.beta-rounds 2 refl)
  head-typed k4 = N.conversion (At.scheme-typed N.empty (At.K4 z t))
    (Dep.family-sorted (N.universe z) (family-typed k4)) (CD.beta-rounds 2 refl)
  head-typed k5 = N.conversion (At.scheme-typed N.empty (At.K5 z t))
    (Dep.family-sorted (N.universe z) (family-typed k5)) (CD.beta-rounds 2 refl)
  head-typed (k14 q) = N.conversion (At.scheme-typed N.empty (At.K14 z t q))
    (Dep.family-sorted (N.universe z) (family-typed (k14 q))) (CD.beta-rounds 2 refl)
  head-typed (k17 q) = N.conversion (At.scheme-typed N.empty (At.K17 z t q))
    (Dep.family-sorted (N.universe z) (family-typed (k17 q))) (CD.beta-rounds 2 refl)
  head-typed (k18 q) = N.conversion (At.scheme-typed N.empty (At.K18 z t q))
    (Dep.family-sorted (N.universe z) (family-typed (k18 q))) (CD.beta-rounds 2 refl)

module Build (a b z t : Nat) (Z : P.Code zero)
  (hZ : N.Typ N.empty (P.expand Z) (Map.input a b (R.U z))) (tag : Prefix) where
  F h : P.Code zero
  F = P.atom (Indices.family z t tag)
  h = P.atom (Indices.head z t tag)
  code = Map.Instance.code a b zero (Indices.rank z t tag) (P.universe z) F h Z
  classifier = Map.Instance.classifier a b zero (Indices.rank z t tag) (P.universe z) F h Z
  typed : N.Typ N.empty (P.expand code) classifier
  typed = Map.Instance.typed a b zero (Indices.rank z t tag) (P.universe z) F h Z
    (N.universe z) (Indices.family-typed z t tag) (Indices.head-typed z t tag) hZ
  normal = Map.Instance.normal a b zero (Indices.rank z t tag) (P.universe z) F h Z
  forward : R.Steps (P.expand code) normal
  forward = Map.Instance.forward a b zero (Indices.rank z t tag) (P.universe z) F h Z
