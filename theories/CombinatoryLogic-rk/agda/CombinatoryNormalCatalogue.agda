{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalCatalogue where

-- Fixed catalogue terms constructed through the intrinsic normal algebra.
-- Their canonical/proper/original-typing certificates are built by its actual
-- operations; the source code fields remain independent pure programs.
open import PTSPrelude
import CombinatoryAnnotatedCode as Code
import CombinatoryCanonicalAtoms as Old
import CombinatoryNormalAlgebra as N
import NativeTyping as Native
import NativeConfluence as Confluence
open import Cubical.Data.Unit using (tt)
open import FiniteSyntax using (fzero; fsuc)
import NativeCombinators as NC
import NativeCatalogueAtoms as NA
import NativeInversion as Inversion
import BoundedReduction as Raw
private module T = Code.Syntax Code.CatalogueAtom

module Identity (a : Nat) where
  U : N.Type Native.empty Old.empty zero
  U = N.universe a
  A = N.as-type a (N.convert (N.universe a) Native.beta-refl (N.newest U))
  inner = N.function A (N.newest A)
  term = N.function U inner

  read-agrees : N.read-term term ≡ NA.I1 a
  read-agrees = refl

module Constant (a b : Nat) where
  U : N.Type Native.empty Old.empty zero
  U = N.universe a
  A = N.as-type a (N.convert (N.universe a) Native.beta-refl (N.newest U))
  V : N.Type (N.native-extension U) (N.code-extension U) zero
  V = N.universe b
  A₂ = N.weaken-type V A
  B = N.as-type b (N.convert (N.universe b) Native.beta-refl (N.newest V))
  B₃ = N.weaken-type A₂ B
  tail = N.function B₃ (N.weaken-term B₃ (N.newest A₂))
  term = N.function U (N.function V (N.function A₂ tail))

  read-agrees : N.read-term term ≡ NC.K a b
  read-agrees = refl

module SortProduct (a b : Nat) where
  U : N.Type Native.empty Old.empty zero
  U = N.universe a
  A = N.as-type a (N.convert (N.universe a) Native.beta-refl (N.newest U))
  term = N.function U (N.as-term (N.product A (N.universe b)))

  read-agrees : N.read-term term ≡ NA.I6 a b
  read-agrees = refl

module SortLambda (a b : Nat) where
  U : N.Type Native.empty Old.empty zero
  U = N.universe a
  A = N.as-type a (N.convert (N.universe a) Native.beta-refl (N.newest U))
  term = N.function U (N.function A (N.as-term (N.universe b)))

  read-agrees : N.read-term term ≡ NA.I7 a b
  read-agrees = refl

module ProductFamily (a b c : Nat) where
  U : N.Type Native.empty Old.empty zero
  U = N.universe a
  A = N.as-type a (N.convert (N.universe a) Native.beta-refl (N.newest U))
  F = N.product A (N.universe b)
  term = N.function U (N.as-term (N.product F (N.universe c)))

  read-agrees : N.read-term term ≡ NA.P3 a b c
  read-agrees = refl

module Product (a b : Nat) where
  U : N.Type Native.empty Old.empty zero
  U = N.universe a
  A = N.as-type a (N.convert (N.universe a) Native.beta-refl (N.newest U))
  F = N.product A (N.universe b)
  A₂ = N.weaken-type F A
  A₃ = N.weaken-type A₂ A₂
  B₃ = N.weaken-term A₂ (N.newest F)
  wf₃ = N.extension-wellformed (N.extension-wellformed (N.extension-wellformed Native.wf-empty U) F) A₂
  domain-path = N.weaken-type-read A₂ A₂ ∙ cong Raw.shift (N.weaken-type-read F A)
  function-path = N.weaken-type-read A₂ (N.weaken-type F F) ∙ cong Raw.shift (N.weaken-type-read F F)
    ∙ cong (λ D → Raw.pi D (Raw.U b)) (sym domain-path)
  family = N.convert (N.product A₃ (N.universe b)) (Inversion.beta-path function-path) B₃
  Bx = N.apply-type-family wf₃ A₃ b family (N.newest A₂)
  term = N.function U (N.function F (N.as-term (N.product A₂ Bx)))
  Bx-exact : N.read-type Bx ≡ Raw.app (Raw.var (fsuc fzero)) (Raw.var fzero)
  Bx-exact = sym (Confluence.normal-steps-identity (tt , tt , tt)
    (N.apply-type-family-forwards wf₃ A₃ b family (N.newest A₂)))
  read-agrees : N.read-term term ≡ NC.P a b
  read-agrees = cong (λ E → Raw.lam (Raw.U a) (Raw.lam (Raw.pi (Raw.var fzero) (Raw.U b))
    (Raw.pi (Raw.var (fsuc fzero)) E))) Bx-exact
