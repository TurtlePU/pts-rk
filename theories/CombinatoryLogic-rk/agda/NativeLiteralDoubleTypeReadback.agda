{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDoubleTypeReadback where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralDoubleTypeMap as Map
import NativeLiteralSProductMetadata as Meta
import NativeTyping as N
import NativeLeibniz as L
import DependentCombinatoryReadback as Read
import BoundedReduction as R

module Build (a b z e : Nat) (h G : P.Code zero) (source : N.Term zero)
  (hh : N.Typ N.empty (P.expand h) (L.arrow (R.U z) (R.U e)))
  (hG : N.Typ N.empty (P.expand G) (Meta.sort₂ a b z))
  (source-forward : R.Steps (P.expand G) source) where
  code = Map.Build.code a b z e h G hh hG
  typed = Map.Build.typed a b z e h G hh hG
  normal : N.Term zero
  normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.app (R.shift (R.shift (P.expand h)))
      (R.app (R.app (R.shift (R.shift source)) (R.var (fsuc fzero))) (R.var fzero))))
  forward : R.Steps (P.expand code) normal
  forward = R.steps-trans (Map.Build.forward a b z e h G hh hG)
    (R.steps-lam R.done (R.steps-lam R.done
      (R.steps-app R.done (R.steps-app (R.steps-app
        (Read.rename-steps fsuc (Read.rename-steps fsuc source-forward)) R.done) R.done))))
