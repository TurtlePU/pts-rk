{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedCategory where

open import PTSPrelude
open import CombinatoryCheckedNormal
open import CombinatoryCheckedSubstitutions using (Sub; environment)
open import CombinatoryCheckedComprehension using (identity; valuation)
open import CombinatoryCheckedComposition using (compose)
open import CombinatoryCheckedEquality using (sub-beta)
import CombinatoryCheckedComposition as Composition
import CombinatoryCanonicalMetadata as Canon
import CombinatoryMetadataWitnesses as Witness
import NativeTyping as Native
import NativeValuations as V
import NativeConfluence as Confluence
import NativeInversion as Inversion
private variable k l m n : Nat

identity-agrees : (Γ : Con n) → V.Same (valuation (identity Γ)) (V.identity (native Γ))
identity-agrees Γ i = Witness.same-read {Θ = scope Γ} (environment (identity Γ) i) (Canon.neutral (Canon.free i)) refl

compose-agrees : {Γ : Con n} {Δ : Con m} {Θ : Con l} (σ : Sub Δ Θ) (τ : Sub Γ Δ)
  → V.Equivalent (valuation (compose σ τ)) (V.compose (valuation σ) (valuation τ))
compose-agrees σ τ i = Native.beta-sym (Confluence.steps-beta (Composition.Compose.forwards σ τ i))

identity-left : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) → compose (identity Δ) σ ≡ σ
identity-left {Δ = Δ} σ = sub-beta λ i → Native.beta-trans (compose-agrees (identity Δ) σ i)
  (Inversion.beta-path (V.compose-same {σ = valuation (identity Δ)} {σ′ = V.identity (native Δ)}
    {τ = valuation σ} {τ′ = valuation σ} (identity-agrees Δ) (λ j → refl) i))

identity-right : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) → compose σ (identity Γ) ≡ σ
identity-right {Γ = Γ} σ = sub-beta λ i → Native.beta-trans (compose-agrees σ (identity Γ) i)
  (Inversion.beta-path (V.compose-same {σ = valuation σ} {σ′ = valuation σ}
    {τ = valuation (identity Γ)} {τ′ = V.identity (native Γ)} (λ j → refl) (identity-agrees Γ) i
    ∙ V.compose-right-identity (valuation σ) i))

associative : {Γ : Con n} {Δ : Con m} {Θ : Con l} {Ξ : Con k}
  (σ : Sub Θ Ξ) (τ : Sub Δ Θ) (υ : Sub Γ Δ)
  → compose (compose σ τ) υ ≡ compose σ (compose τ υ)
associative σ τ υ = sub-beta λ i → Native.beta-trans (compose-agrees (compose σ τ) υ i)
  (Native.beta-trans (V.act-beta (valuation υ) (compose-agrees σ τ i))
    (Native.beta-trans (Inversion.beta-path (V.compose-associative (valuation σ) (valuation τ) (valuation υ) i))
      (Native.beta-trans
        (V.equivalent-action {σ = V.compose (valuation τ) (valuation υ)} {τ = valuation (compose τ υ)}
          (λ j → Native.beta-sym (compose-agrees τ υ j)) (V.images (valuation σ) i))
        (Native.beta-sym (compose-agrees σ (compose τ υ) i)))))
