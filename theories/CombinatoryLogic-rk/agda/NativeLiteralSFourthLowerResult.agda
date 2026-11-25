{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSFourthLowerResult where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralArrow as Arrow
import NativeLiteralDoubleMap as Map
import NativeLiteralDependentComposition as Dep
import NativeLiteralSProductMetadata as Meta
import NativeLiteralConstantDomain as CD
import NativeTyping as N
import DependentCombinatoryReadback as Read
import BoundedReduction as R

module Build (a b c : Nat) where
  rF = max (suc a) (max (suc b) c)
  rD = max (suc a) b
  rOutput = max (suc rF) rD
  D F h G : P.Code zero
  D = P.universe rD
  F = P.atom (At.K13 rD rF rOutput)
  h = Arrow.CodomainFirst.code rF rD
  G = P.atom (At.P1 a b)
  hD = N.universe {Γ = N.empty} rD
  hF = At.scheme-typed N.empty (At.K13 rD rF rOutput)
  hh = N.conversion (Arrow.CodomainFirst.typed rF rD N.empty N.wf-empty)
    (Dep.family-sorted hD hF) (CD.beta-rounds 2 refl)
  hG : N.Typ N.empty (P.expand G) (Meta.sort₂ a b rD)
  hG = N.conversion (At.scheme-typed N.empty (At.P1 a b))
    (Meta.sort₂-typed a b rD) (CD.beta-rounds 2 refl)
  code : P.Code zero
  code = Map.Instance.code a b zero 1 D F h G
  preliminary = Map.Instance.typed a b zero 1 D F h G hD hF hh hG
  normal : N.Term zero
  normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.lam (R.U rF) (R.pi (R.var fzero)
      (R.pi (R.var (fsuc (fsuc (fsuc fzero))))
        (R.app (R.var (fsuc (fsuc (fsuc fzero)))) (R.var fzero))))))
  classifier : N.Term zero
  classifier = Map.input a b (At.subject (At.P5 rF rOutput))
  normal-typed : N.Typ N.empty normal classifier
  normal-typed = N.abstraction (N.universe a)
    (N.abstraction (N.product (N.lookup-var fzero) (N.universe b))
      (N.abstraction (N.universe rF)
        (N.product (N.lookup-var fzero)
          (N.product (N.lookup-var (fsuc (fsuc (fsuc fzero))))
            (N.application (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var fzero))))))
  intermediate : N.Term zero
  intermediate = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.app (R.shift (R.shift (Arrow.CodomainFirst.normal rF rD)))
      (R.app (R.app (R.shift (R.shift (P.expand G))) (R.var (fsuc fzero))) (R.var fzero))))
  forward : R.Steps (P.expand code) normal
  forward = R.steps-trans (Map.Instance.forward a b zero 1 D F h G)
    (R.steps-trans (R.steps-lam R.done (R.steps-lam R.done
      (R.steps-app (Read.rename-steps fsuc (Read.rename-steps fsuc (Arrow.CodomainFirst.forward rF rD))) R.done)))
      (R.rounds-sound 8 intermediate))
  typed : N.Typ N.empty (P.expand code) classifier
  typed = P.retype-forward {t = code} N.wf-empty (_ , preliminary) normal-typed forward
