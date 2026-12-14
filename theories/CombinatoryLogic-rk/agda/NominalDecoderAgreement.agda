{-# OPTIONS --cubical --safe --guardedness #-}
module NominalDecoderAgreement where
open import PTSPrelude
open import NominalModel using (Model)
open import NominalModelCodes using (CodeLaws)
open import NominalStructure using (body; code)
open import NativeTyping using (Beta; beta-trans)
open import NativeInversion using (beta-path)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import Cubical.HITs.PropositionalTruncation as PT
import NominalStructure
import NominalModelCodes as Codes
import NominalOperations as N
import NormalizedFamilies as F
import NormalizedNaturalModel as Native

module Laws (m : Model) (laws : CodeLaws m) where
  open NominalStructure.Structure m
  open Codes.Laws m laws
  abstract
    decode-beta : {Γ : Con} (r : Nat) (t : Tm Γ)
      (p : tyOf t ≡ (zero , universe r)) (D : Ty Γ r)
      → ∥ Beta (body t) (code D) ∥₁ → El r t p ≡ D
    decode-beta {Γ} r t p D eq = cong (N.ty {Γ} {r})
      (F.nf-path {Γ = Native.context (N.rawCon Γ)}
        {t = N.rawTy (El r t p)} {u = N.rawTy D}
        (F.normal-equal (F.normal (N.rawTy (El r t p))) (F.normal (N.rawTy D))
          (PT.map (λ e → beta-trans (beta-path (El-code r t p)) e) eq)))
