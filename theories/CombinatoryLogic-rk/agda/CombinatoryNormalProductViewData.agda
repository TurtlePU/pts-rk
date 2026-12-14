{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalProductViewData where

-- The ordinary canonical product exposure also records its literal source
-- constructor and pure view equation for independent source derivations.
open import PTSPrelude
open import Cubical.Data.Empty using (rec)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Maybe using (just)
import CombinatoryAnnotatedBracket as C
import CombinatoryAnnotatedCode as A
import CombinatoryCanonicalAtoms as Atom
import CombinatoryHereditary as H
import CombinatoryHereditaryViews as Views
import CombinatoryNormalAlgebra as N
import CombinatoryNormalProductView as V
import CombinatoryCanonicalMetadata as Canon
import CombinatoryMetadataTyping as Meta
import CombinatoryCanonicalInputs as Inputs
import DependentStrongImages as Strong
import NativeTyping as Native
import NativeConfluence as Confluence
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n r : Nat

record Product (Γ : Native.Context n) (Δ : C.Context n) {t : T.Code n} (p : Canon.Canonical Δ t) : Set where
  constructor product
  field
    value : V.Product Γ Δ (Meta.read p)
    code : t ≡ Atom.product Δ (V.Product.domain-rank value) (V.Product.family-rank value)
      (N.Type.code (V.Product.domain value)) (N.Type.code (V.Product.family value))
  view : H.product-view t ≡ just (H.product (V.Product.domain-rank value) (V.Product.family-rank value)
    (N.Type.code (V.Product.domain value)) (N.Type.code (V.Product.family value)))
  view = cong H.product-view code ∙ Views.product-product Δ (V.Product.domain-rank value) (V.Product.family-rank value)
    (N.Type.code (V.Product.domain value)) (N.Type.code (V.Product.family value))

private
  inspect : {Γ : Native.Context n} {Δ : C.Context n} {t : T.Code n}
    (p : Canon.Canonical Δ t) → Meta.Proper Γ p → Confluence.IsPi (Meta.read p) → Product Γ Δ p
  inspect (Canon.universe i) proper impossible = rec impossible
  inspect (Canon.neutral (Canon.free i)) proper impossible = rec impossible
  inspect (Canon.neutral (Canon.application a b D body nD nb nf nx)) proper impossible = rec impossible
  inspect (Canon.function a D body nD nb) proper impossible = rec impossible
  inspect (Canon.product a b D body nD nb) (hD , hb , pD , pb) ispi =
    product (V.product a b (N.normal-type D (N.type-evidence nD pD hD))
      (N.normal-type body (N.type-evidence nb pb hb)) refl) refl

  normal-pi : {t D : Native.Term n} {E : Native.Term (suc n)}
    → Raw.Normal t → Native.Beta t (Raw.pi D E) → Confluence.IsPi t
  normal-pi nt eq with Confluence.beta-common-reduct eq
  ... | u , left , right = subst Confluence.IsPi (sym (Confluence.normal-steps-identity nt left))
    (fst (Confluence.steps-pi-parts right tt))

expose : {Γ : Native.Context n} {Δ : C.Context n} (A : N.Type Γ Δ r)
  {D : Native.Term n} {E : Native.Term (suc n)}
  → Native.Beta (N.read-type A) (Raw.pi D E)
  → Product Γ Δ (N.TypeEvidence.canonical (N.Type.evidence A))
expose A eq = inspect (N.TypeEvidence.canonical (N.Type.evidence A)) (N.TypeEvidence.proper (N.Type.evidence A))
  (normal-pi (Strong.readback-normal (Inputs.strong (Canon.normal (N.TypeEvidence.canonical (N.Type.evidence A))))) eq)
