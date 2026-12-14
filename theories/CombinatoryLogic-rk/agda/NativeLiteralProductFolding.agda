{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralProductFolding where

-- Fold exposed sort binders back to products, using the literal P atom.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralComposition as Comp
import NativeTyping as N
import NativeCombinators as NC
import BoundedReduction as R

module Outer {n : Nat} (a c : Nat) (g : P.Code n) where
  code : P.Code n
  code = P.apply (P.apply (P.atom (At.P1 zero c)) (P.universe a)) g
  typed : {Γ : N.Context n} → N.Typ Γ (P.expand g) (R.pi (R.U a) (R.U c))
    → N.Typ Γ (P.expand code) (R.U (max 1 c))
  typed {Γ} hg = N.application (N.application (At.scheme-typed Γ (At.P1 zero c)) (N.universe a)) hg
  forward : {body : N.Term (suc n)} → R.Steps (P.expand g) (R.lam (R.U a) body)
    → R.Steps (P.expand code) (R.pi (R.U a) body)
  forward pg = R.steps-trans (NC.P-beta zero c (R.U a) (P.expand g))
    (R.steps-pi R.done (P.opened-forward pg))

module Inner {n : Nat} (a b c : Nat) (g : P.Code n) where
  f : P.Code n
  f = P.apply (P.atom (At.P1 zero c)) (P.universe b)
  module C = Comp.Instance.Applied zero 1 zero (P.universe a)
    (P.atom (At.P5 b c)) (P.universe (max 1 c)) f g
  code : P.Code n
  code = C.program
  typed : {Γ : N.Context n}
    → N.Typ Γ (P.expand g) (R.pi (R.U a) (R.pi (R.U b) (R.U c)))
    → N.Typ Γ (P.expand code) (R.pi (R.U a) (R.U (max 1 c)))
  typed {Γ} hg = C.program-typed (N.universe a) (At.scheme-typed Γ (At.P5 b c))
    (N.universe (max 1 c)) (N.application (At.scheme-typed Γ (At.P1 zero c)) (N.universe b)) hg
  forward : {body : N.Term (suc (suc n))}
    → R.Steps (P.expand g) (R.lam (R.U a) (R.lam (R.U b) body))
    → R.Steps (P.expand code) (R.lam (R.U a) (R.pi (R.U b) body))
  forward {body} pg = R.steps-trans C.program-forward (R.steps-lam R.done
    (R.steps-trans (R.steps-app R.done (P.opened-forward pg))
      (R.steps-trans (NC.P-beta zero c (R.U b) (R.lam (R.U b) body))
        (R.steps-pi R.done (P.opened-forward R.done)))))
