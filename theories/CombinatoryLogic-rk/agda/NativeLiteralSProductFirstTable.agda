{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSProductFirstTable where

open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueBasis as Basis
import CatalogueStages as St
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralDoubleApply as Double
import NativeLiteralConstantDomain as CD
import NativeLiteralVaryingValue as VV
import NativeLiteralVaryingFamily as VF
import NativeLiteralPointwise as Point
import NativeLiteralArrow as Arrow
import NativeLiteralSClassifierFamilies as Maps
import NativeLiteralPolymorphicMap as PolyMap
import NativeLiteralDependentComposition as Dep
import NativeLiteralProgramSubstitution as Action
import NativeSubstitutionExtension as Env
import NativeTyping as N
import NativeSubstitution as Sub
import NativePreservation as Pres
import NativeConfluence as Conf
import NativeAlgebra as A
import NativeLeibniz as L
import BoundedReduction as R

data Prefix : Set where
  s1 s4 s5 s6 s7 : Prefix
  s11 s12 s15 s16 s17 s20 s21 s22 s23 : Nat → Prefix

module Indices (a b : Nat) where
  rs = St.domain-ranks (Basis.S a (suc b) zero)
  r1 = St.suffix-rank rs zero (fsuc fzero)
  r2 = St.suffix-rank rs zero (fsuc (fsuc fzero))
  r3 = St.suffix-rank rs zero (fsuc (fsuc (fsuc fzero)))
  r4 = St.suffix-rank rs zero (fsuc (fsuc (fsuc (fsuc fzero))))
  r5 = St.suffix-rank rs zero (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
  p3 = St.take-ranks rs (fsuc (fsuc (fsuc fzero)))
  p4 = St.take-ranks rs (fsuc (fsuc (fsuc (fsuc fzero))))
  p5 = St.take-ranks rs (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
  m31 = St.suffix-rank p3 zero (fsuc fzero)
  m32 = St.suffix-rank p3 zero (fsuc (fsuc fzero))
  m41 = St.suffix-rank p4 zero (fsuc fzero)
  m42 = St.suffix-rank p4 zero (fsuc (fsuc fzero))
  m43 = St.suffix-rank p4 zero (fsuc (fsuc (fsuc fzero)))
  m51 = St.suffix-rank p5 zero (fsuc fzero)
  m52 = St.suffix-rank p5 zero (fsuc (fsuc fzero))
  m53 = St.suffix-rank p5 zero (fsuc (fsuc (fsuc fzero)))
  m54 = St.suffix-rank p5 zero (fsuc (fsuc (fsuc (fsuc fzero))))
  head : Prefix → At.Label
  head s1 = At.S1 a (suc b) zero zero
  head s4 = At.S4 a (suc b) zero zero
  head s5 = At.S5 a (suc b) zero zero
  head s6 = At.S6 a (suc b) zero zero
  head s7 = At.S7 a (suc b) zero zero
  head (s11 r) = At.S11 a (suc b) zero r
  head (s15 r) = At.S15 a (suc b) zero r
  head (s16 r) = At.S16 a (suc b) zero r
  head (s20 r) = At.S20 a (suc b) zero r
  head (s21 r) = At.S21 a (suc b) zero r
  head (s22 r) = At.S22 a (suc b) zero r
  head (s12 r) = At.S12 a (suc b) zero r
  head (s17 r) = At.S17 a (suc b) zero r
  head (s23 r) = At.S23 a (suc b) zero r
  type-head : Prefix → At.Label
  type-head s1 = At.S3 a (suc b) zero zero
  type-head s4 = At.P3 a (suc b) r2
  type-head s5 = At.S10 a (suc b) zero r3
  type-head s6 = At.S14 a (suc b) zero r4
  type-head s7 = At.S19 a (suc b) zero r5
  type-head (s11 r) = At.P3 a (suc b) m32
  type-head (s15 r) = At.P3 a (suc b) m42
  type-head (s16 r) = At.S10 a (suc b) zero m43
  type-head (s20 r) = At.P3 a (suc b) m52
  type-head (s21 r) = At.S10 a (suc b) zero m53
  type-head (s22 r) = At.S14 a (suc b) zero m54
  type-head (s12 r) = At.S10 a (suc b) zero zero
  type-head (s17 r) = At.S14 a (suc b) zero zero
  type-head (s23 r) = At.S19 a (suc b) zero zero
  body-head : Prefix → At.Label
  body-head s1 = At.S4 a (suc b) zero zero
  body-head s4 = At.P8 a (suc b) r2
  body-head s5 = At.S11 a (suc b) zero r3
  body-head s6 = At.S15 a (suc b) zero r4
  body-head s7 = At.S20 a (suc b) zero r5
  body-head (s11 r) = At.P8 a (suc b) m32
  body-head (s15 r) = At.P8 a (suc b) m42
  body-head (s16 r) = At.S11 a (suc b) zero m43
  body-head (s20 r) = At.P8 a (suc b) m52
  body-head (s21 r) = At.S11 a (suc b) zero m53
  body-head (s22 r) = At.S15 a (suc b) zero m54
  body-head (s12 r) = At.S11 a (suc b) zero zero
  body-head (s17 r) = At.S15 a (suc b) zero zero
  body-head (s23 r) = At.S20 a (suc b) zero zero
  rank1 rank2 : Prefix → Nat
  rank1 s1 = r1
  rank1 s4 = suc (suc a)
  rank1 s5 = m31
  rank1 s6 = m41
  rank1 s7 = m51
  rank1 (s11 r) = suc (suc a)
  rank1 (s15 r) = suc (suc a)
  rank1 (s16 r) = m31
  rank1 (s20 r) = suc (suc a)
  rank1 (s21 r) = m31
  rank1 (s22 r) = m41
  rank1 (s12 r) = m31
  rank1 (s17 r) = m41
  rank1 (s23 r) = m51
  rank2 s1 = r2
  rank2 s4 = zero
  rank2 s5 = m32
  rank2 s6 = m42
  rank2 s7 = m52
  rank2 (s11 r) = zero
  rank2 (s15 r) = zero
  rank2 (s16 r) = m32
  rank2 (s20 r) = zero
  rank2 (s21 r) = m32
  rank2 (s22 r) = m42
  rank2 (s12 r) = m32
  rank2 (s17 r) = m42
  rank2 (s23 r) = m52

module Table (a b c : Nat) where
  module Data (tag : Prefix) where
    module I = Indices a b
    d = suc a
    r1 = I.rank1 tag
    r2 = I.rank2 tag
    e = r2
    X Y D H3 H4 H T4 : P.Code zero
    X = P.universe a
    Y = P.atom (At.I6 a b)
    D = P.atom (At.I6 a (suc b))
    H3 = P.atom (I.type-head tag)
    H4 = P.atom (I.body-head tag)
    H = P.atom (I.head tag)
    T4 = P.atom (At.P3 a (suc b) e)
    hX = N.universe {Γ = N.empty} a
    hY = At.scheme-typed N.empty (At.I6 a b)
    hD = At.scheme-typed N.empty (At.I6 a (suc b))
    hH4 = At.scheme-typed N.empty (I.body-head tag)
    hH = At.scheme-typed N.empty (I.head tag)
    hT4 = At.scheme-typed N.empty (At.P3 a (suc b) e)

  head-sorted : (tag : Prefix) → let open Data tag in N.Typ N.empty (P.expand H3) (L.arrow (P.expand X) (R.U r1))
  head-sorted s1 = let open Data s1 in At.scheme-typed N.empty (I.type-head s1)
  head-sorted s4 = let open Data s4 in At.scheme-typed N.empty (I.type-head s4)
  head-sorted s5 = let open Data s5 in At.scheme-typed N.empty (I.type-head s5)
  head-sorted s6 = let open Data s6 in At.scheme-typed N.empty (I.type-head s6)
  head-sorted s7 = let open Data s7 in At.scheme-typed N.empty (I.type-head s7)
  head-sorted (s11 r) = let open Data (s11 r) in At.scheme-typed N.empty (I.type-head (s11 r))
  head-sorted (s15 r) = let open Data (s15 r) in At.scheme-typed N.empty (I.type-head (s15 r))
  head-sorted (s16 r) = let open Data (s16 r) in At.scheme-typed N.empty (I.type-head (s16 r))
  head-sorted (s20 r) = let open Data (s20 r) in At.scheme-typed N.empty (I.type-head (s20 r))
  head-sorted (s21 r) = let open Data (s21 r) in At.scheme-typed N.empty (I.type-head (s21 r))
  head-sorted (s22 r) = let open Data (s22 r) in At.scheme-typed N.empty (I.type-head (s22 r))
  head-sorted (s12 r) = let open Data (s12 r) in At.scheme-typed N.empty (I.type-head (s12 r))
  head-sorted (s17 r) = let open Data (s17 r) in At.scheme-typed N.empty (I.type-head (s17 r))
  head-sorted (s23 r) = let open Data (s23 r) in At.scheme-typed N.empty (I.type-head (s23 r))

  body-typed : (tag : Prefix) → let open Data tag in N.Typ N.empty (P.expand H4) (Dep.family (P.expand X) (P.expand T4))
  body-typed s1 = let open Data s1 in N.conversion (At.scheme-typed N.empty (I.body-head s1)) (Dep.family-sorted hX (At.scheme-typed N.empty (At.P3 a (suc b) (I.rank2 s1)))) (CD.beta-rounds 2 refl)
  body-typed s4 = let open Data s4 in N.conversion (At.scheme-typed N.empty (I.body-head s4)) (Dep.family-sorted hX (At.scheme-typed N.empty (At.P3 a (suc b) (I.rank2 s4)))) (CD.beta-rounds 2 refl)
  body-typed s5 = let open Data s5 in N.conversion (At.scheme-typed N.empty (I.body-head s5)) (Dep.family-sorted hX (At.scheme-typed N.empty (At.P3 a (suc b) (I.rank2 s5)))) (CD.beta-rounds 2 refl)
  body-typed s6 = let open Data s6 in N.conversion (At.scheme-typed N.empty (I.body-head s6)) (Dep.family-sorted hX (At.scheme-typed N.empty (At.P3 a (suc b) (I.rank2 s6)))) (CD.beta-rounds 2 refl)
  body-typed s7 = let open Data s7 in N.conversion (At.scheme-typed N.empty (I.body-head s7)) (Dep.family-sorted hX (At.scheme-typed N.empty (At.P3 a (suc b) (I.rank2 s7)))) (CD.beta-rounds 2 refl)
  body-typed (s11 r) = let open Data (s11 r) in N.conversion (At.scheme-typed N.empty (I.body-head (s11 r))) (Dep.family-sorted hX (At.scheme-typed N.empty (At.P3 a (suc b) (I.rank2 (s11 r))))) (CD.beta-rounds 2 refl)
  body-typed (s15 r) = let open Data (s15 r) in N.conversion (At.scheme-typed N.empty (I.body-head (s15 r))) (Dep.family-sorted hX (At.scheme-typed N.empty (At.P3 a (suc b) (I.rank2 (s15 r))))) (CD.beta-rounds 2 refl)
  body-typed (s16 r) = let open Data (s16 r) in N.conversion (At.scheme-typed N.empty (I.body-head (s16 r))) (Dep.family-sorted hX (At.scheme-typed N.empty (At.P3 a (suc b) (I.rank2 (s16 r))))) (CD.beta-rounds 2 refl)
  body-typed (s20 r) = let open Data (s20 r) in N.conversion (At.scheme-typed N.empty (I.body-head (s20 r))) (Dep.family-sorted hX (At.scheme-typed N.empty (At.P3 a (suc b) (I.rank2 (s20 r))))) (CD.beta-rounds 2 refl)
  body-typed (s21 r) = let open Data (s21 r) in N.conversion (At.scheme-typed N.empty (I.body-head (s21 r))) (Dep.family-sorted hX (At.scheme-typed N.empty (At.P3 a (suc b) (I.rank2 (s21 r))))) (CD.beta-rounds 2 refl)
  body-typed (s22 r) = let open Data (s22 r) in N.conversion (At.scheme-typed N.empty (I.body-head (s22 r))) (Dep.family-sorted hX (At.scheme-typed N.empty (At.P3 a (suc b) (I.rank2 (s22 r))))) (CD.beta-rounds 2 refl)
  body-typed (s12 r) = let open Data (s12 r) in N.conversion (At.scheme-typed N.empty (I.body-head (s12 r))) (Dep.family-sorted hX (At.scheme-typed N.empty (At.P3 a (suc b) (I.rank2 (s12 r))))) (CD.beta-rounds 2 refl)
  body-typed (s17 r) = let open Data (s17 r) in N.conversion (At.scheme-typed N.empty (I.body-head (s17 r))) (Dep.family-sorted hX (At.scheme-typed N.empty (At.P3 a (suc b) (I.rank2 (s17 r))))) (CD.beta-rounds 2 refl)
  body-typed (s23 r) = let open Data (s23 r) in N.conversion (At.scheme-typed N.empty (I.body-head (s23 r))) (Dep.family-sorted hX (At.scheme-typed N.empty (At.P3 a (suc b) (I.rank2 (s23 r))))) (CD.beta-rounds 2 refl)

  head-typed : (tag : Prefix) → let open Data tag in N.Typ N.empty (P.expand H) (Dep.family (P.expand X) (P.expand H3))
  head-typed s1 = let open Data s1 in N.conversion (At.scheme-typed N.empty (I.head s1)) (Dep.family-sorted hX (At.scheme-typed N.empty (I.type-head s1))) (CD.beta-rounds 2 refl)
  head-typed s4 = let open Data s4 in N.conversion (At.scheme-typed N.empty (I.head s4)) (Dep.family-sorted hX (At.scheme-typed N.empty (I.type-head s4))) (CD.beta-rounds 2 refl)
  head-typed s5 = let open Data s5 in N.conversion (At.scheme-typed N.empty (I.head s5)) (Dep.family-sorted hX (At.scheme-typed N.empty (I.type-head s5))) (CD.beta-rounds 2 refl)
  head-typed s6 = let open Data s6 in N.conversion (At.scheme-typed N.empty (I.head s6)) (Dep.family-sorted hX (At.scheme-typed N.empty (I.type-head s6))) (CD.beta-rounds 2 refl)
  head-typed s7 = let open Data s7 in N.conversion (At.scheme-typed N.empty (I.head s7)) (Dep.family-sorted hX (At.scheme-typed N.empty (I.type-head s7))) (CD.beta-rounds 2 refl)
  head-typed (s11 r) = let open Data (s11 r) in N.conversion (At.scheme-typed N.empty (I.head (s11 r))) (Dep.family-sorted hX (At.scheme-typed N.empty (I.type-head (s11 r)))) (CD.beta-rounds 2 refl)
  head-typed (s15 r) = let open Data (s15 r) in N.conversion (At.scheme-typed N.empty (I.head (s15 r))) (Dep.family-sorted hX (At.scheme-typed N.empty (I.type-head (s15 r)))) (CD.beta-rounds 2 refl)
  head-typed (s16 r) = let open Data (s16 r) in N.conversion (At.scheme-typed N.empty (I.head (s16 r))) (Dep.family-sorted hX (At.scheme-typed N.empty (I.type-head (s16 r)))) (CD.beta-rounds 2 refl)
  head-typed (s20 r) = let open Data (s20 r) in N.conversion (At.scheme-typed N.empty (I.head (s20 r))) (Dep.family-sorted hX (At.scheme-typed N.empty (I.type-head (s20 r)))) (CD.beta-rounds 2 refl)
  head-typed (s21 r) = let open Data (s21 r) in N.conversion (At.scheme-typed N.empty (I.head (s21 r))) (Dep.family-sorted hX (At.scheme-typed N.empty (I.type-head (s21 r)))) (CD.beta-rounds 2 refl)
  head-typed (s22 r) = let open Data (s22 r) in N.conversion (At.scheme-typed N.empty (I.head (s22 r))) (Dep.family-sorted hX (At.scheme-typed N.empty (I.type-head (s22 r)))) (CD.beta-rounds 2 refl)
  head-typed (s12 r) = let open Data (s12 r) in N.conversion (At.scheme-typed N.empty (I.head (s12 r))) (Dep.family-sorted hX (At.scheme-typed N.empty (I.type-head (s12 r)))) (CD.beta-rounds 2 refl)
  head-typed (s17 r) = let open Data (s17 r) in N.conversion (At.scheme-typed N.empty (I.head (s17 r))) (Dep.family-sorted hX (At.scheme-typed N.empty (I.type-head (s17 r)))) (CD.beta-rounds 2 refl)
  head-typed (s23 r) = let open Data (s23 r) in N.conversion (At.scheme-typed N.empty (I.head (s23 r))) (Dep.family-sorted hX (At.scheme-typed N.empty (I.type-head (s23 r)))) (CD.beta-rounds 2 refl)

  module Programs (tag : Prefix) where
    open Data tag public
    module T where
      Γ1 = Double.Template.Γ1 zero d d e
      Γ2 = Double.Template.Γ2 zero d d e
      Γ3 = Double.Template.Γ3 zero d d e
      Γ4 = Double.Template.Γ4 zero d d e
      Γ5 = Double.Template.Γ5 zero d d e
      Γ = Double.Template.Γ zero d d e
      ρ = Double.Template.ρ zero d d e
    hH3 = head-sorted tag
    hH4-family = body-typed tag
    hH-family = head-typed tag
    module BV where
      code = VF.Instance.code zero d d X Y D
      normal = VF.Instance.normal zero d d X Y D
      typed = VF.Instance.typed zero d d X Y D
      forward = VF.Instance.forward zero d d X Y D
    module CV where
      code = VV.Instance.code zero d (suc d) X Y T4 H4
      normal = VV.Instance.normal zero d (suc d) X Y T4 H4
      typed = VV.Instance.typed zero d (suc d) X Y T4 H4
      forward = VV.Instance.forward zero d (suc d) X Y T4 H4
    module FV where
      code = VV.Instance.code zero d r1 X Y H3 H
      normal = VV.Instance.normal zero d r1 X Y H3 H
      typed = VV.Instance.typed zero d r1 X Y H3 H
      forward = VV.Instance.forward zero d r1 X Y H3 H
    module GV where
      code = PolyMap.SortMap.code a b c
      typed = PolyMap.SortMap.typed a b c
      product-normal = PolyMap.SortMap.product-normal a b c
      product-forward = PolyMap.SortMap.product-forward a b c
    hBV = BV.typed hX hY hD
    hCV = CV.typed hX hY hT4 hH4-family
    hFV = FV.typed hX hY hH3 hH-family
    hGV = GV.typed N.empty
    module HC where
      code = Point.Binary.code zero zero zero zero X (P.universe d) (P.universe (suc d)) (P.universe (max (suc d) (suc d))) (Arrow.Arrow.code d (suc d)) Y T4
      normal = Point.Binary.normal zero zero zero zero X (P.universe d) (P.universe (suc d)) (P.universe (max (suc d) (suc d))) (Arrow.Arrow.code d (suc d)) Y T4
      typed = Point.Binary.typed zero zero zero zero X (P.universe d) (P.universe (suc d)) (P.universe (max (suc d) (suc d))) (Arrow.Arrow.code d (suc d)) Y T4
      forward = Point.Binary.forward zero zero zero zero X (P.universe d) (P.universe (suc d)) (P.universe (max (suc d) (suc d))) (Arrow.Arrow.code d (suc d)) Y T4
    module HF where
      code = Point.Binary.code zero zero zero zero X (P.universe d) (P.universe r1) (P.universe (max (suc d) r1)) (Arrow.Arrow.code d r1) Y H3
      normal = Point.Binary.normal zero zero zero zero X (P.universe d) (P.universe r1) (P.universe (max (suc d) r1)) (Arrow.Arrow.code d r1) Y H3
      typed = Point.Binary.typed zero zero zero zero X (P.universe d) (P.universe r1) (P.universe (max (suc d) r1)) (Arrow.Arrow.code d r1) Y H3
      forward = Point.Binary.forward zero zero zero zero X (P.universe d) (P.universe r1) (P.universe (max (suc d) r1)) (Arrow.Arrow.code d r1) Y H3
    module HG where
      code = Point.Binary.code zero zero zero zero X (P.universe d) (P.universe d) (P.universe (max (suc d) d)) (Arrow.Arrow.code d d) Y D
      normal = Point.Binary.normal zero zero zero zero X (P.universe d) (P.universe d) (P.universe (max (suc d) d)) (Arrow.Arrow.code d d) Y D
      typed = Point.Binary.typed zero zero zero zero X (P.universe d) (P.universe d) (P.universe (max (suc d) d)) (Arrow.Arrow.code d d) Y D
      forward = Point.Binary.forward zero zero zero zero X (P.universe d) (P.universe d) (P.universe (max (suc d) d)) (Arrow.Arrow.code d d) Y D
    hHC = HC.typed hX (N.universe d) (N.universe (suc d))
      (N.universe (max (suc d) (suc d))) (Arrow.Arrow.typed d (suc d) N.empty N.wf-empty) hY hT4
    hHF = HF.typed hX (N.universe d) (N.universe r1)
      (N.universe (max (suc d) r1)) (Arrow.Arrow.typed d r1 N.empty N.wf-empty) hY hH3
    hHG = HG.typed hX (N.universe d) (N.universe d)
      (N.universe (max (suc d) d)) (Arrow.Arrow.typed d d N.empty N.wf-empty) hY hD
  
    x y B C f g : N.Term zero
    x = P.expand X
    y = P.expand Y
    B = BV.normal
    C = CV.normal
    f = FV.normal
    g = GV.product-normal
    sourceB = Pres.subject-reductions N.wf-empty hBV BV.forward
    sourceC = Pres.subject-reductions N.wf-empty hCV CV.forward
    sourcef = Pres.subject-reductions N.wf-empty hFV FV.forward
    sourceg = Pres.subject-reductions N.wf-empty hGV GV.product-forward
    σ0 : Fin zero → N.Term zero
    σ0 ()
    σ1 = Env.cons σ0 x
    σ2 = Env.cons σ1 y
    σ3 = Env.cons σ2 B
    σ4 = Env.cons σ3 C
    σ5 = Env.cons σ4 f
    σ = Env.cons σ5 g
  
    -- Each declaration is sorted independently in the finite source context.
    d0 = N.universe {Γ = N.empty} zero
    d1 = L.arrow-sorted {Γ = T.Γ1} (N.lookup-var fzero) (N.universe d)
    d2 = N.product {Γ = T.Γ2} (N.lookup-var (fsuc fzero))
      (L.arrow-sorted (N.application (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)) (N.universe d))
    d3 = N.product {Γ = T.Γ3} (N.lookup-var (fsuc (fsuc fzero)))
      (N.product (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var fzero))
        (N.product (N.application (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero)) (N.universe e)))
    d4 = N.product {Γ = T.Γ4} (N.lookup-var (fsuc (fsuc (fsuc fzero))))
      (N.product (N.application (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var fzero))
        (N.product (N.application (N.application (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero))
          (N.application (N.application (N.application (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var (fsuc (fsuc fzero)))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero))))
    d5 = N.product {Γ = T.Γ5} (N.lookup-var (fsuc (fsuc (fsuc (fsuc fzero)))))
      (N.product (N.application (N.lookup-var (fsuc (fsuc (fsuc (fsuc fzero))))) (N.lookup-var fzero))
        (N.application (N.application (N.lookup-var (fsuc (fsuc (fsuc (fsuc fzero))))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero)))
    v0 : Sub.TypedSub N.empty N.empty σ0
    v0 ()
    v1 : Sub.TypedSub T.Γ1 N.empty σ1
    v1 = Env.typed-cons {Γ = N.empty} {σ = σ0} v0 hX
    v2 : Sub.TypedSub T.Γ2 N.empty σ2
    v2 = Env.cons-convert v1 d1 hY (CD.beta-rounds 2 refl)
    v3 : Sub.TypedSub T.Γ3 N.empty σ3
    v3 = Env.cons-convert v2 d2 sourceB (CD.beta-rounds 4 refl)
    v4 : Sub.TypedSub T.Γ4 N.empty σ4
    v4 = Env.cons-convert v3 d3 sourceC (CD.beta-rounds 8 refl)

  five-valid : (tag : Prefix) → let open Programs tag in Sub.TypedSub T.Γ5 N.empty σ5
  five-valid s1 = let open Programs s1 in Env.cons-convert v4 d4 sourcef (CD.beta-rounds 8 refl)
  five-valid s4 = let open Programs s4 in Env.cons-convert v4 d4 sourcef (CD.beta-rounds 8 refl)
  five-valid s5 = let open Programs s5 in Env.cons-convert v4 d4 sourcef (CD.beta-rounds 8 refl)
  five-valid s6 = let open Programs s6 in Env.cons-convert v4 d4 sourcef (CD.beta-rounds 8 refl)
  five-valid s7 = let open Programs s7 in Env.cons-convert v4 d4 sourcef (CD.beta-rounds 8 refl)
  five-valid (s11 r) = let open Programs (s11 r) in Env.cons-convert v4 d4 sourcef (CD.beta-rounds 8 refl)
  five-valid (s15 r) = let open Programs (s15 r) in Env.cons-convert v4 d4 sourcef (CD.beta-rounds 8 refl)
  five-valid (s16 r) = let open Programs (s16 r) in Env.cons-convert v4 d4 sourcef (CD.beta-rounds 8 refl)
  five-valid (s20 r) = let open Programs (s20 r) in Env.cons-convert v4 d4 sourcef (CD.beta-rounds 8 refl)
  five-valid (s21 r) = let open Programs (s21 r) in Env.cons-convert v4 d4 sourcef (CD.beta-rounds 8 refl)
  five-valid (s22 r) = let open Programs (s22 r) in Env.cons-convert v4 d4 sourcef (CD.beta-rounds 8 refl)
  five-valid (s12 r) = let open Programs (s12 r) in Env.cons-convert v4 d4 sourcef (CD.beta-rounds 8 refl)
  five-valid (s17 r) = let open Programs (s17 r) in Env.cons-convert v4 d4 sourcef (CD.beta-rounds 8 refl)
  five-valid (s23 r) = let open Programs (s23 r) in Env.cons-convert v4 d4 sourcef (CD.beta-rounds 8 refl)

  module Inputs (tag : Prefix) where
    open Programs tag public
    valid : Sub.TypedSub T.Γ N.empty σ
    valid = Env.cons-convert (five-valid tag) d5 sourceg (CD.beta-rounds 8 refl)
  
    θ : Fin 9 → P.Code zero
    θ i = R.caseFin i HG.code (λ j → R.caseFin j HF.code (λ k → R.caseFin k HC.code
      (λ l → R.caseFin l GV.code (λ m → R.caseFin m FV.code (λ n → R.caseFin n CV.code
        (λ o → R.caseFin o BV.code (λ p → R.caseFin p Y (λ q → R.caseFin q X (λ ())))))))))
    typed-slots : (i : Fin 9) → P.Typed N.empty (θ i)
    typed-slots i = A.fin-cases (λ i → P.Typed N.empty (θ i)) i (_ , hHG)
      (λ j → A.fin-cases (λ j → P.Typed N.empty (θ (fsuc j))) j (_ , hHF)
        (λ k → A.fin-cases (λ k → P.Typed N.empty (θ (fsuc (fsuc k)))) k (_ , hHC)
          (λ l → A.fin-cases (λ l → P.Typed N.empty (θ (fsuc (fsuc (fsuc l))))) l (_ , hGV)
            (λ m → A.fin-cases (λ m → P.Typed N.empty (θ (fsuc (fsuc (fsuc (fsuc m)))))) m (_ , hFV)
              (λ n → A.fin-cases (λ n → P.Typed N.empty (θ (fsuc (fsuc (fsuc (fsuc (fsuc n))))))) n (_ , hCV)
                (λ o → A.fin-cases (λ o → P.Typed N.empty (θ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc o)))))))) o (_ , hBV)
                  (λ p → A.fin-cases (λ p → P.Typed N.empty (θ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc p))))))))) p (_ , hY)
                    (λ q → A.fin-cases (λ q → P.Typed N.empty (θ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc q)))))))))) q (_ , hX) (λ ())))))))))
    inputs : (i : Fin 6) → R.Steps (P.expand (θ (fsuc (fsuc (fsuc i))))) (σ i)
    inputs i = A.fin-cases (λ i → R.Steps (P.expand (θ (fsuc (fsuc (fsuc i))))) (σ i)) i GV.product-forward
      (λ j → A.fin-cases (λ j → R.Steps (P.expand (θ (fsuc (fsuc (fsuc (fsuc j)))))) (σ (fsuc j))) j FV.forward
        (λ k → A.fin-cases (λ k → R.Steps (P.expand (θ (fsuc (fsuc (fsuc (fsuc (fsuc k))))))) (σ (fsuc (fsuc k)))) k CV.forward
          (λ l → A.fin-cases (λ l → R.Steps (P.expand (θ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc l)))))))) (σ (fsuc (fsuc (fsuc l))))) l BV.forward
            (λ m → A.fin-cases (λ m → R.Steps (P.expand (θ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc m))))))))) (σ (fsuc (fsuc (fsuc (fsuc m)))))) m R.done
              (λ n → A.fin-cases (λ n → R.Steps (P.expand (θ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc n)))))))))) (σ (fsuc (fsuc (fsuc (fsuc (fsuc n))))))) n R.done (λ ()))))))
    input-index : (i : Fin 6) → T.ρ (fsuc (fsuc (fsuc i))) ≡ R.var i
    input-index = (λ i → A.fin-cases (λ i → T.ρ (fsuc (fsuc (fsuc i))) ≡ R.var i) i refl (λ j → A.fin-cases (λ j → T.ρ (fsuc (fsuc (fsuc (fsuc j)))) ≡ R.var (fsuc j)) j refl (λ k → A.fin-cases (λ k → T.ρ (fsuc (fsuc (fsuc (fsuc (fsuc k))))) ≡ R.var (fsuc (fsuc k))) k refl (λ l → A.fin-cases (λ l → T.ρ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc l)))))) ≡ R.var (fsuc (fsuc (fsuc l)))) l refl (λ m → A.fin-cases (λ m → T.ρ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc m))))))) ≡ R.var (fsuc (fsuc (fsuc (fsuc m))))) m refl (λ n → A.fin-cases (λ n → T.ρ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc n)))))))) ≡ R.var (fsuc (fsuc (fsuc (fsuc (fsuc n)))))) n refl (λ ())))))))

  classifier-related : (tag : Prefix) → let open Inputs tag in N.Beta HF.normal (R.replace σ (T.ρ (fsuc fzero)))
  classifier-related s1 = let open Inputs s1 in CD.beta-rounds 32 refl
  classifier-related s4 = let open Inputs s4 in CD.beta-rounds 32 refl
  classifier-related s5 = let open Inputs s5 in CD.beta-rounds 32 refl
  classifier-related s6 = let open Inputs s6 in CD.beta-rounds 32 refl
  classifier-related s7 = let open Inputs s7 in CD.beta-rounds 32 refl
  classifier-related (s11 r) = let open Inputs (s11 r) in CD.beta-rounds 32 refl
  classifier-related (s15 r) = let open Inputs (s15 r) in CD.beta-rounds 32 refl
  classifier-related (s16 r) = let open Inputs (s16 r) in CD.beta-rounds 32 refl
  classifier-related (s20 r) = let open Inputs (s20 r) in CD.beta-rounds 32 refl
  classifier-related (s21 r) = let open Inputs (s21 r) in CD.beta-rounds 32 refl
  classifier-related (s22 r) = let open Inputs (s22 r) in CD.beta-rounds 32 refl
  classifier-related (s12 r) = let open Inputs (s12 r) in CD.beta-rounds 32 refl
  classifier-related (s17 r) = let open Inputs (s17 r) in CD.beta-rounds 32 refl
  classifier-related (s23 r) = let open Inputs (s23 r) in CD.beta-rounds 32 refl

  module Output (tag : Prefix) where
    open Inputs tag public
    betas : (i : Fin 9) → N.Beta (P.expand (θ i)) (R.replace σ (T.ρ i))
    betas i = A.fin-cases (λ i → N.Beta (P.expand (θ i)) (R.replace σ (T.ρ i))) i
      (N.beta-trans (Conf.steps-beta HG.forward) (CD.beta-rounds 32 refl))
      (λ j → A.fin-cases (λ j → N.Beta (P.expand (θ (fsuc j))) (R.replace σ (T.ρ (fsuc j)))) j
        (N.beta-trans (Conf.steps-beta HF.forward) (classifier-related tag))
        (λ k → A.fin-cases (λ k → N.Beta (P.expand (θ (fsuc (fsuc k)))) (R.replace σ (T.ρ (fsuc (fsuc k))))) k
          (N.beta-trans (Conf.steps-beta HC.forward) (CD.beta-rounds 32 refl))
          (λ l → subst (N.Beta (P.expand (θ (fsuc (fsuc (fsuc l))))))
            (cong (R.replace σ) (sym (input-index l))) (Conf.steps-beta (inputs l)))))
    module Result where
      code = Double.CloseConverted.code zero d d e σ valid θ typed-slots betas inputs
      normal = Double.CloseConverted.normal zero d d e σ valid θ typed-slots betas inputs
      typed = Double.CloseConverted.typed zero d d e σ valid θ typed-slots betas inputs
      forward = Double.CloseConverted.forward zero d d e σ valid θ typed-slots betas inputs
    code = Result.code
    typed = Result.typed
    normal : N.Term zero
    normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
      (R.app (R.app (At.subject (I.head tag)) (R.var (fsuc fzero)))
        (R.lam (R.var (fsuc fzero)) (R.pi (R.app (R.var (fsuc fzero)) (R.var fzero)) (R.U c)))))

  forward : (tag : Prefix) → let open Output tag in R.Steps (P.expand code) normal
  forward s1 = let open Output s1 in R.steps-trans Result.forward
      (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
        (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
          (R.next (R.app-left R.beta) (R.next R.beta R.done)))))
  forward s4 = let open Output s4 in R.steps-trans Result.forward
      (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
        (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
          (R.next (R.app-left R.beta) (R.next R.beta R.done)))))
  forward s5 = let open Output s5 in R.steps-trans Result.forward
      (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
        (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
          (R.next (R.app-left R.beta) (R.next R.beta R.done)))))
  forward s6 = let open Output s6 in R.steps-trans Result.forward
      (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
        (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
          (R.next (R.app-left R.beta) (R.next R.beta R.done)))))
  forward s7 = let open Output s7 in R.steps-trans Result.forward
      (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
        (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
          (R.next (R.app-left R.beta) (R.next R.beta R.done)))))
  forward (s11 r) = let open Output (s11 r) in R.steps-trans Result.forward
      (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
        (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
          (R.next (R.app-left R.beta) (R.next R.beta R.done)))))
  forward (s15 r) = let open Output (s15 r) in R.steps-trans Result.forward
      (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
        (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
          (R.next (R.app-left R.beta) (R.next R.beta R.done)))))
  forward (s16 r) = let open Output (s16 r) in R.steps-trans Result.forward
      (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
        (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
          (R.next (R.app-left R.beta) (R.next R.beta R.done)))))
  forward (s20 r) = let open Output (s20 r) in R.steps-trans Result.forward
      (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
        (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
          (R.next (R.app-left R.beta) (R.next R.beta R.done)))))
  forward (s21 r) = let open Output (s21 r) in R.steps-trans Result.forward
      (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
        (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
          (R.next (R.app-left R.beta) (R.next R.beta R.done)))))
  forward (s22 r) = let open Output (s22 r) in R.steps-trans Result.forward
      (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
        (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
          (R.next (R.app-left R.beta) (R.next R.beta R.done)))))
  forward (s12 r) = let open Output (s12 r) in R.steps-trans Result.forward
      (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
        (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
          (R.next (R.app-left R.beta) (R.next R.beta R.done)))))
  forward (s17 r) = let open Output (s17 r) in R.steps-trans Result.forward
      (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
        (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
          (R.next (R.app-left R.beta) (R.next R.beta R.done)))))
  forward (s23 r) = let open Output (s23 r) in R.steps-trans Result.forward
      (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
        (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
          (R.next (R.app-left R.beta) (R.next R.beta R.done)))))

module Build (a b c : Nat) (tag : Prefix) where
  open Table.Output a b c tag public
  forward = Table.forward a b c tag
