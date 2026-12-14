{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalMetadata where

-- A stronger normal invariant on the SAME source grammar. Every family
-- annotation is the deterministic bracket of an opened canonical codomain.
-- The fixed declaration context is part of the invariant, not a runtime
-- binder representation. Original typing of these trees remains separate.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryCanonicalInputs as N
import CombinatoryFullMeasure as Measure
open import Cubical.Data.Nat.Order using (_<_; <-trans)
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

mutual
  data Canonical (Γ : C.Context n) : T.Code n → Set where
    universe : (i : Nat) → Canonical Γ (T.universe i)
    neutral : {t : T.Code n} → Neutral Γ t → Canonical Γ t
    function : (a : Nat) (D : T.Code n) (body : T.Code (suc n))
      → Canonical Γ D → Canonical (Atom.extend Γ a D) body
      → Canonical Γ (C.compile-fixed Γ a D body)
    product : (a b : Nat) (D : T.Code n) (body : T.Code (suc n))
      → Canonical Γ D → Canonical (Atom.extend Γ a D) body
      → Canonical Γ (Atom.product Γ a b D body)

  data Neutral (Γ : C.Context n) : T.Code n → Set where
    free : (i : Fin n) → Neutral Γ (T.var i)
    application : (a b : Nat) (D : T.Code n) (body : T.Code (suc n))
      {f x : T.Code n}
      → Canonical Γ D → Canonical (Atom.extend Γ a D) body
      → Neutral Γ f → Canonical Γ x
      → Neutral Γ (T.application a b D (C.compile-fixed Γ a D body) f x)

mutual
  normal : {Γ : C.Context n} {t : T.Code n} → Canonical Γ t → N.Normal t
  normal (universe i) = N.universe i
  normal (neutral p) = N.neutral (neutral-normal p)
  normal {Γ = Γ} (function a D body nD nb) = N.function Γ a D body (normal nD) (normal nb)
  normal {Γ = Γ} (product a b D body nD nb) = N.product Γ a b D body (normal nD) (normal nb)

  neutral-normal : {Γ : C.Context n} {t : T.Code n} → Neutral Γ t → N.Neutral t
  neutral-normal (free i) = N.free i
  neutral-normal (application a b D body nD nb nf nx) = N.application (neutral-normal nf) (normal nx)

family-body-smaller : (Γ : C.Context n) (a b : Nat) (D : T.Code n) (body : T.Code (suc n))
  (f x : T.Code n) → Measure.size body < Measure.size (T.application a b D (C.compile-fixed Γ a D body) f x)
family-body-smaller Γ a b D body f x = <-trans
  (Measure.compile-body-smaller A.classifier-program Γ a D body)
  (Measure.application-family-smaller a b D (C.compile-fixed Γ a D body) f x)
