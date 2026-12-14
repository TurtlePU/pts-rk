{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSCompositionInputs where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralVaryingFamily as VF
import NativeLiteralVaryingValue as VV
import NativeLiteralDependentComposition as Dep
import NativeLiteralSProductMetadata as Meta
import NativeLiteralConstantDomain as CD
import NativeLiteralComposition as Comp
import NativeTyping as N
import NativeLeibniz as L
import BoundedReduction as R

module Build (a b c : Nat) where
  d = suc a
  r = max (suc b) c
  s = max (suc a) r
  X Y D H TH : P.Code zero
  X = P.universe a
  Y = P.atom (At.I6 a b)
  D = P.atom (At.I6 a r)
  H = P.atom (At.P1 a r)
  TH = P.atom (At.P3 a r s)
  hX = N.universe {Γ = N.empty} a
  hY = At.scheme-typed N.empty (At.I6 a b)
  hD = At.scheme-typed N.empty (At.I6 a r)
  hTH = At.scheme-typed N.empty (At.P3 a r s)
  hH = N.conversion (At.scheme-typed N.empty (At.P1 a r))
    (Dep.family-sorted hX hTH) (CD.beta-rounds 2 refl)
  module Domain where
    code = VF.Instance.code zero d d X Y D
    classifier = Meta.sort₂ a b d
    typed : N.Typ N.empty (P.expand code) classifier
    typed = N.conversion (VF.Instance.typed zero d d X Y D hX hY hD)
      (Meta.sort₂-typed a b d) (CD.beta-rounds 4 refl)
    normal : N.Term zero
    normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
      (R.pi (R.var (fsuc fzero)) (R.U r)))
    forward : R.Steps (P.expand code) normal
    forward = R.steps-trans (VF.Instance.forward zero d d X Y D)
      (R.rounds-sound 4 (VF.Instance.normal zero d d X Y D))
  module FunctionType where
    code = VF.Instance.code zero d (suc d) X Y TH
    classifier = Meta.sort₂ a b (suc d)
    typed : N.Typ N.empty (P.expand code) classifier
    typed = N.conversion (VF.Instance.typed zero d (suc d) X Y TH hX hY hTH)
      (Meta.sort₂-typed a b (suc d)) (CD.beta-rounds 4 refl)
    normal : N.Term zero
    normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
      (R.pi (R.pi (R.var (fsuc fzero)) (R.U r)) (R.U s)))
    forward : R.Steps (P.expand code) normal
    forward = R.steps-trans (VF.Instance.forward zero d (suc d) X Y TH)
      (R.rounds-sound 4 (VF.Instance.normal zero d (suc d) X Y TH))
  module Function where
    code = VV.Instance.code zero d (suc d) X Y TH H
    typed = VV.Instance.typed zero d (suc d) X Y TH H hX hY hTH hH
    normal : N.Term zero
    normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
      (R.app (At.subject (At.P1 a r)) (R.var (fsuc fzero))))
    forward : R.Steps (P.expand code) normal
    forward = R.steps-trans (VV.Instance.forward zero d (suc d) X Y TH H)
      (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done) R.done))

  module Codomain where
    F h : P.Code zero
    F = P.atom (At.I6 d zero)
    h = P.atom (At.I7 d s)
    module Type where
      code = Comp.Instance.Applied.program zero zero zero X (P.universe d) (P.universe (suc d)) F D
      typed = Comp.Instance.Applied.program-typed zero zero zero X (P.universe d) (P.universe (suc d)) F D
        hX (N.universe d) (N.universe (suc d)) (At.scheme-typed N.empty (At.I6 d zero)) hD
    module Value where
      code = Dep.Instance.code zero zero (suc d) X (P.universe d) F h D
      typed = Dep.Instance.typed zero zero (suc d) X (P.universe d) F h D
        hX (N.universe d) (At.scheme-typed N.empty (At.I6 d zero))
        (N.conversion (At.scheme-typed N.empty (At.I7 d s))
          (Dep.family-sorted (N.universe d) (At.scheme-typed N.empty (At.I6 d zero))) (CD.beta-rounds 2 refl)) hD
      precisely-typed = N.conversion typed (Dep.family-sorted hX Type.typed) (CD.beta-rounds 16 refl)
  module CodomainType where
    code = VF.Instance.code zero d (suc d) X Y Codomain.Type.code
    classifier = Meta.sort₂ a b (suc d)
    typed : N.Typ N.empty (P.expand code) classifier
    typed = N.conversion (VF.Instance.typed zero d (suc d) X Y Codomain.Type.code hX hY Codomain.Type.typed)
      (Meta.sort₂-typed a b (suc d)) (CD.beta-rounds 4 refl)
    normal : N.Term zero
    normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
      (R.pi (R.pi (R.var (fsuc fzero)) (R.U r)) (R.U zero)))
    forward : R.Steps (P.expand code) normal
    forward = R.steps-trans (VF.Instance.forward zero d (suc d) X Y Codomain.Type.code)
      (R.rounds-sound 16 (VF.Instance.normal zero d (suc d) X Y Codomain.Type.code))
  module CodomainFamily where
    code = VV.Instance.code zero d (suc d) X Y Codomain.Type.code Codomain.Value.code
    classifier : N.Term zero
    classifier = R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b))
      (R.pi (R.pi (R.var (fsuc fzero)) (R.U r)) (R.U zero)))
    typed : N.Typ N.empty (P.expand code) classifier
    typed = N.conversion
      (VV.Instance.typed zero d (suc d) X Y Codomain.Type.code Codomain.Value.code hX hY Codomain.Type.typed Codomain.Value.precisely-typed)
      (N.product (N.universe a) (N.product (N.product (N.lookup-var fzero) (N.universe b))
        (N.product (N.product (N.lookup-var (fsuc fzero)) (N.universe r)) (N.universe zero))))
      (CD.beta-rounds 16 refl)
    normal : N.Term zero
    normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
      (R.lam (R.pi (R.var (fsuc fzero)) (R.U r)) (R.U s)))
    forward : R.Steps (P.expand code) normal
    forward = R.steps-trans (VV.Instance.forward zero d (suc d) X Y Codomain.Type.code Codomain.Value.code)
      (R.rounds-sound 16 (VV.Instance.normal zero d (suc d) X Y Codomain.Type.code Codomain.Value.code))
