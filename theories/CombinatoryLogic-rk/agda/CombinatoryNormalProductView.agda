{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalProductView where

-- Original beta and canonical readback expose an actual canonical product.
-- Its domain and contextual family carry the existing original certificates.
open import PTSPrelude
open import Cubical.Data.Empty using (rec)
open import Cubical.Data.Unit using (tt)
import CombinatoryAnnotatedBracket as C
import CombinatoryAnnotatedCode as A
import CombinatoryNormalAlgebra as N
import CombinatoryCanonicalMetadata as Canon
import CombinatoryMetadataTyping as Meta
import CombinatoryCanonicalInputs as Inputs
import DependentStrongImages as Strong
import NativeTyping as Native
import NativeConfluence as Confluence
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n r : Nat

record Product (Γ : Native.Context n) (Δ : C.Context n) (t : Native.Term n) : Set where
  constructor product
  field
    domain-rank family-rank : Nat
    domain : N.Type Γ Δ domain-rank
    family : N.Type (N.native-extension domain) (N.code-extension domain) family-rank
    read : t ≡ Raw.pi (N.read-type domain) (N.read-type family)

private
  inspect : {Γ : Native.Context n} {Δ : C.Context n} {t : T.Code n}
    (p : Canon.Canonical Δ t) → Meta.Proper Γ p → Confluence.IsPi (Meta.read p)
    → Product Γ Δ (Meta.read p)
  inspect (Canon.universe i) proper impossible = rec impossible
  inspect (Canon.neutral (Canon.free i)) proper impossible = rec impossible
  inspect (Canon.neutral (Canon.application a b D body nD nb nf nx)) proper impossible = rec impossible
  inspect (Canon.function a D body nD nb) proper impossible = rec impossible
  inspect (Canon.product a b D body nD nb) (hD , hb , pD , pb) ispi =
    product a b (N.normal-type D (N.type-evidence nD pD hD))
      (N.normal-type body (N.type-evidence nb pb hb)) refl

  normal-pi : {t D : Native.Term n} {E : Native.Term (suc n)}
    → Raw.Normal t → Native.Beta t (Raw.pi D E) → Confluence.IsPi t
  normal-pi nt eq with Confluence.beta-common-reduct eq
  ... | u , left , right = subst Confluence.IsPi (sym (Confluence.normal-steps-identity nt left))
    (fst (Confluence.steps-pi-parts right tt))

expose : {Γ : Native.Context n} {Δ : C.Context n} (A : N.Type Γ Δ r)
  {D : Native.Term n} {E : Native.Term (suc n)}
  → Native.Beta (N.read-type A) (Raw.pi D E) → Product Γ Δ (N.read-type A)
expose A eq = inspect (N.TypeEvidence.canonical (N.Type.evidence A)) (N.TypeEvidence.proper (N.Type.evidence A))
  (normal-pi (Strong.readback-normal (Inputs.strong (Canon.normal (N.TypeEvidence.canonical (N.Type.evidence A))))) eq)
