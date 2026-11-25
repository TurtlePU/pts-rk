{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedComprehensionLaws where

open import PTSPrelude
open import CombinatoryCheckedNormal
open import CombinatoryCheckedSubstitutions using (Sub)
open import CombinatoryCheckedComprehension using (empty; pair; first; second)
open import CombinatoryCheckedEquality using (sub-path; term-path-over)
open import CombinatoryCheckedReindexing using (reindex-type)
import CombinatoryCheckedSubstitutions as S
import CombinatoryCheckedOperations as M
import CatalogueStages as Stage
private variable m n r : Nat

terminal : {Γ : Con n} (σ : Sub Γ M.empty) → σ ≡ empty Γ
terminal σ = sub-path (funExt λ ())

first-pair : {Γ : Con n} {Δ : Con m} (A : Ty Δ r) (σ : Sub Γ Δ)
  (x : Tm (reindex-type σ A)) → first A (pair A σ x) ≡ σ
first-pair A σ x = refl

second-pair : {Γ : Con n} {Δ : Con m} (A : Ty Δ r) (σ : Sub Γ Δ)
  (x : Tm (reindex-type σ A))
  → PathP (λ i → Tm (reindex-type (first-pair A σ x i) A)) (second A (pair A σ x)) x
second-pair A σ x = term-path-over (cong (λ τ → reindex-type τ A) (first-pair A σ x)) refl

pair-eta : {Γ : Con n} {Δ : Con m} (A : Ty Δ r) (σ : Sub Γ (M.extension Δ A))
  → pair A (first A σ) (second A σ) ≡ σ
pair-eta A σ = sub-path (funExt λ i → Stage.fin-cases
  (λ i → S.Sub.images (pair A (first A σ) (second A σ)) i ≡ S.Sub.images σ i)
  i refl (λ j → refl))
