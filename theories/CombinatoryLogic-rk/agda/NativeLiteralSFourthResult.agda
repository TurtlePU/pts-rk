{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSFourthResult where

-- The result type constant under F and f, with its original A/B dependence.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralArrow as Arrow
import NativeLiteralDoubleMap as Map
import NativeLiteralDependentComposition as Dep
import NativeLiteralConstantDomain as CD
import NativeTyping as N
import NativeSubstitution as Sub
import NativeLeibniz as L
import BoundedReduction as R
import DependentCombinatoryReadback as Read

module Build (a b rF : Nat) where
  rD = max (suc a) b
  D Z F h G : P.Code zero
  D = P.universe rD
  Z = P.atom (At.I5 rF rD)
  F = P.constant zero zero D (P.universe (suc rF)) Z
  h = Arrow.CodomainFirst.middle rF rD
  G = P.atom (At.P1 a b)
  hD = N.universe {Γ = N.empty} rD
  hZ = At.scheme-typed N.empty (At.I5 rF rD)
  hF = P.constant-typed {D = D} {E = P.universe (suc rF)} {t = Z}
    zero zero hD (N.universe (suc rF)) hZ
  hh = N.conversion (Arrow.CodomainFirst.middle-typed rF rD N.empty N.wf-empty)
    (Dep.family-sorted hD hF) (CD.beta-rounds 4 refl)
  hG = At.scheme-typed N.empty (At.P1 a b)
  code = Map.Instance.code a b zero (suc rF) D F h G
  classifier = Map.input a b (P.expand Z)
  typed : N.Typ N.empty (P.expand code) classifier
  typed = N.conversion (Map.Instance.typed a b zero (suc rF) D F h G hD hF hh hG)
    (N.product (N.universe a) (N.product (L.arrow-sorted (N.lookup-var fzero) (N.universe b))
      (Sub.weakening (Sub.weakening hZ)))) (CD.beta-rounds 4 refl)
  normal : N.Term zero
  normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.lam (R.U rF) (R.lam (R.var fzero)
      (R.pi (R.var (fsuc (fsuc (fsuc fzero))))
        (R.app (R.var (fsuc (fsuc (fsuc fzero)))) (R.var fzero))))))
  middle-normal : N.Term zero
  middle-normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.app (R.shift (R.shift (Arrow.CodomainFirst.middle-normal rF rD)))
      (R.app (R.app (R.shift (R.shift (P.expand G))) (R.var (fsuc fzero))) (R.var fzero))))
  forward : R.Steps (P.expand code) normal
  forward = R.steps-trans (Map.Instance.forward a b zero (suc rF) D F h G)
    (R.steps-trans (R.steps-lam R.done (R.steps-lam R.done
      (R.steps-app (Read.rename-steps fsuc (Read.rename-steps fsuc
        (Arrow.CodomainFirst.middle-forward rF rD))) R.done)))
      (R.rounds-sound 4 middle-normal))
