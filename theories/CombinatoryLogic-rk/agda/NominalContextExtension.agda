{-# OPTIONS --cubical --safe --guardedness #-}
module NominalContextExtension where

-- Context decomposition is ordinary native data.  It lets a contextual
-- displayed graph recover an already interpreted base context and declaration
-- instead of recursively interpreting a synthesized source extension.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (isProp)
open import Cubical.Data.Sigma using (Σ≡Prop)
import NominalOperations as N
import NormalizedNaturalModel as Native

Extension : Set
Extension = Σ N.Con (λ Γ → Σ Nat (N.Ty Γ))

extend : Extension → N.Con
extend (Γ , r , A) = N.ext Γ {r} A

split : N.Con → Extension
split (N.con Native.ε) = N.ε , zero , N.universe zero
split (N.con (Native.ext Γ {r} A)) = N.con Γ , r , N.ty A

split-extend : (x : Extension) → split (extend x) ≡ x
split-extend (N.con Γ , r , N.ty A) = refl

abstract
  extend-injective : {x y : Extension} → extend x ≡ extend y → x ≡ y
  extend-injective {x} {y} p = sym (split-extend x) ∙ cong split p ∙ split-extend y

  extension-fibre-isProp : (Γ : N.Con) → isProp (Σ Extension (λ x → extend x ≡ Γ))
  extension-fibre-isProp Γ (x , p) (y , q) = Σ≡Prop
    (λ z → N.con-isSet (extend z) Γ) (extend-injective (p ∙ sym q))

-- The equality witness is retained; no source typing or interpretation is
-- assumed by this decomposition principle.
ExtensionAt : N.Con → Set
ExtensionAt Γ = Σ Extension (λ x → extend x ≡ Γ)

at-extension : (Γ : N.Con) {r : Nat} (A : N.Ty Γ r) → ExtensionAt (N.ext Γ A)
at-extension Γ {r} A = (Γ , r , A) , refl

open import Agda.Primitive using (lzero)
open import Cubical.Foundations.HLevels using (hProp; isPropΣ)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT

module Displayed (P : Extension → hProp lzero) where
  Witness : N.Con → Set
  Witness Γ = Σ (ExtensionAt Γ) (λ e → fst (P (fst e)))

  witness-isProp : (Γ : N.Con) → isProp (Witness Γ)
  witness-isProp Γ = isPropΣ (extension-fibre-isProp Γ) (λ e → snd (P (fst e)))

  Image : N.Con → hProp lzero
  Image Γ = ∥ Witness Γ ∥₁ , squash₁

  member : (e : Extension) → fst (P e) → fst (Image (extend e))
  member e p = ∣ (e , refl) , p ∣₁

  -- The untruncated witness is proposition-valued because native extension
  -- stores both its base and declaration; no choice principle is involved.
  invert : {Γ : N.Con} → fst (Image Γ) → Witness Γ
  invert {Γ} = PT.rec (witness-isProp Γ) (λ e → e)
