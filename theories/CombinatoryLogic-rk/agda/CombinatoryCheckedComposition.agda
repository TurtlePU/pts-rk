{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedComposition where

-- Composition normalizes each literal image with the direct hereditary
-- worker. Reducing the dependent lookup proves its original substitution
-- typing; no native normalization algorithm selects the output.
open import PTSPrelude
open import Cubical.Data.Maybe using (Maybe)
open import FiniteSyntax using (Fin)
open import CombinatoryCheckedNormal
open import CombinatoryCheckedSubstitutions using (Sub; construct; environment; proper; typed)
open import CombinatoryCheckedReindexing using (budget; bounded)
open import CombinatoryCheckedComprehension using (valuation)
import CombinatoryCheckedSubstitutions as S
import CombinatoryCanonicalMetadata as Canon
import CombinatoryMetadataTyping as Meta
import CombinatoryMetadataWitnesses as Witness
import CombinatoryMetadataEnvironments as Env
import CombinatoryMetadataHereditary as H
import CombinatoryMetadataDerivation as Correct
import CombinatoryAnnotatedCode as A
import CombinatoryPrefixReannotation as Prefix
import CombinatorySourceComputationLaws as Laws
import CombinatorySourceEquality as Eq
import CombinatoryRawBracket as Erase
import NativeTyping as Native
import NativeSubstitution as NativeSub
import NativeValuations as V
import NativePreservation as Preservation
import NativeConfluence as Confluence
import NormalizedSubstitution as Reduction
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable l m n : Nat

module Compose {l m n : Nat} {Γ : Con n} {Δ : Con m} {Θ : Con l}
  (σ : Sub Δ Θ) (τ : Sub Γ Δ) where
  run : Fin l → Maybe (T.Code n)
  run i = H.hereditary (budget Δ) (scope Γ) (S.Sub.images τ) (S.Sub.images σ i)
  images : Fin l → T.Code n
  images i = Prefix.extract (T.universe zero) (run i)

  private
    result : (i : Fin l) → Correct.Evaluated (native Γ) (scope Γ) (run i)
      (Raw.replace (Env.values (environment τ)) (Env.values (environment σ) i))
      (Laws.replace-code (S.Sub.images τ) (S.Sub.images σ i))
    result i = Correct.total (budget Δ) (scope Γ) (environment τ)
      (environment σ i) (wellformed Γ) (proper σ i) (proper τ) (bounded τ) (typed τ) (typed σ i)
    code-agrees : ∀ i → images i ≡ Correct.Evaluated.output (result i)
    code-agrees i = cong (Prefix.extract (T.universe zero)) (Correct.Evaluated.computes (result i))

  abstract
    env : Env.Environment (scope Γ) images
    env i = subst (Canon.Canonical (scope Γ)) (sym (code-agrees i)) (Correct.Evaluated.canonical (result i))

    metadata : Env.Proper (native Γ) env
    metadata i = Witness.proper {Γ = native Γ} (Correct.Evaluated.canonical (result i)) (env i)
      (sym (code-agrees i)) (Correct.Evaluated.metadata (result i))

    image-steps : ∀ i → Raw.Steps (V.images (V.compose (valuation σ) (valuation τ)) i) (Env.values env i)
    image-steps i = subst (Raw.Steps _)
      (Witness.same-read (Correct.Evaluated.canonical (result i)) (env i) (sym (code-agrees i)))
      (Correct.Evaluated.reduces (result i))

    typing : NativeSub.TypedSub (native Θ) (native Γ) (Env.values env)
    typing i = Native.conversion
      (Preservation.subject-reductions (wellformed Γ) (V.images-typed (V.compose (valuation σ) (valuation τ)) i) (image-steps i))
      (Preservation.subject-reductions (wellformed Γ)
        (snd (Preservation.type-correct (wellformed Γ) (V.images-typed (V.compose (valuation σ) (valuation τ)) i)))
        (Reduction.replace-image-steps image-steps (Native.lookup (native Θ) i)))
      (Confluence.steps-beta (Reduction.replace-image-steps image-steps (Native.lookup (native Θ) i)))

  output : Sub Γ Θ
  output = construct Γ Θ images env metadata typing

  abstract
    forwards : ∀ i → Raw.Steps (V.images (V.compose (valuation σ) (valuation τ)) i)
      (V.images (valuation output) i)
    forwards i = subst (Raw.Steps _) (Witness.same-read (env i) (environment output i) refl) (image-steps i)

    source : ∀ i → Eq._≈_ (Laws.replace-code (S.Sub.images τ) (S.Sub.images σ i))
      (Erase.erase (S.Sub.images output i))
    source i = subst (λ t → Eq._≈_ (Laws.replace-code (S.Sub.images τ) (S.Sub.images σ i)) (Erase.erase t))
      (sym (code-agrees i)) (Correct.Evaluated.equation (result i))

compose : {Γ : Con n} {Δ : Con m} {Θ : Con l} → Sub Δ Θ → Sub Γ Δ → Sub Γ Θ
compose = Compose.output
