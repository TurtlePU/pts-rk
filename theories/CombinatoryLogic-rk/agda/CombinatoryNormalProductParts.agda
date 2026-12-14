{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalProductParts where

-- A successful pure product view of a proper canonical classifier yields
-- its original sorted domain and family. The view is syntactic data only.
open import PTSPrelude
open import Cubical.Data.Maybe using (just; nothing)
open import Cubical.Data.Maybe.Properties using (just-inj; ¬nothing≡just)
open import Cubical.Data.Empty using (rec)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryCanonicalMetadata as Canon
import CombinatoryCanonicalInputs as Inputs
import CombinatoryMetadataTyping as Meta
import CombinatoryHereditary as H
import CombinatoryHereditaryViews as Views
import CombinatoryNormalAlgebra as N
import NativeTyping as Native
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

record Parts (Γ : Native.Context n) (Δ : C.Context n) (v : H.Product n) : Set where
  constructor parts
  field
    domain : N.TypeEvidence Γ Δ (H.Product.domain-rank v) (H.Product.domain v)
    family : N.TypeEvidence (Native.extend Γ (Meta.read (N.TypeEvidence.canonical domain)))
      (Atom.extend Δ (H.Product.domain-rank v) (H.Product.domain v))
      (H.Product.family-rank v) (H.Product.body v)

inspect : {Γ : Native.Context n} {Δ : C.Context n} {t : T.Code n} (p : Canon.Canonical Δ t)
  → Meta.Proper Γ p → {v : H.Product n} → H.product-view t ≡ just v → Parts Γ Δ v
inspect (Canon.universe i) hp eq = rec (¬nothing≡just eq)
inspect (Canon.neutral p) hp eq = rec (¬nothing≡just (sym (Inputs.neutral-product (Canon.neutral-normal p)) ∙ eq))
inspect {Δ = Δ} (Canon.function a D body nD nb) hp eq = rec
  (¬nothing≡just (sym (Views.product-compile A.classifier-program Δ a D body) ∙ eq))
inspect {Γ = Γ} {Δ} (Canon.product a b D body nD nb) (hD , hb , pD , pb) {v} eq =
  subst (Parts Γ Δ) (just-inj _ _ (sym (Views.product-product Δ a b D body) ∙ eq))
    (parts (N.type-evidence nD pD hD) (N.type-evidence nb pb hb))
