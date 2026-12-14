{-# OPTIONS --cubical --safe --guardedness #-}
module NominalReindexingCodes where
open import PTSPrelude
open import NominalModel using (Model)
open import NominalStructure using (code; body)
import NominalStructure
import NominalOperations as N
import NormalizedNaturalModel as M
import NormalizedFamilies as F
import NormalizedInference as I
import NormalizedComprehension as NC
import NormalizedSubstitution as NS
import BoundedReduction as R
import NativeTyping as Typing
open import NativeInversion using (beta-path)
open import NativeAlgebra using (replace-renaming)
open import FiniteSyntax using (Fin)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import Cubical.HITs.PropositionalTruncation as PT

-- Ordinary raw-action soundness at arbitrary inputs. This prevents a proof
-- of weakening from unfolding a specialized native normalizer during checking.
record Reindexing (m : Model) : Set where
  open NominalStructure.Structure m
  field
    type-sound : {Γ Δ : Con} {r : Nat} (T : Ty Δ r) (σ : Sub Γ Δ)
      → ∥ Typing.Beta (R.replace (NS.sub-images (N.rawSub σ)) (code T)) (code (subTy T σ)) ∥₁
    term-sound : {Γ Δ : Con} (t : Tm Δ) (σ : Sub Γ Δ)
      → ∥ Typing.Beta (R.replace (NS.sub-images (N.rawSub σ)) (body t)) (body (subTm t σ)) ∥₁

module Laws (m : Model) (action : Reindexing m) where
  open NominalStructure.Structure m
  open Reindexing action
  abstract
    ty-rename : {Γ Δ : Con} {r : Nat} (σ : Sub Γ Δ)
      (ρ : Fin (M.length (N.rawCon Δ)) → Fin (M.length (N.rawCon Γ)))
      → NS.sub-images (N.rawSub σ) ≡ (λ i → R.var (ρ i)) → (T : Ty Δ r)
      → code (subTy T σ) ≡ R.rename ρ (code T)
    ty-rename σ ρ e T = F.normal-equal
      (F.normal (N.rawTy (subTy T σ))) (NC.normal-renaming ρ (code T) (F.normal (N.rawTy T)))
      (PT.map (λ p → Typing.beta-trans (Typing.beta-sym p)
        (beta-path (cong (λ τ → R.replace τ (code T)) e ∙ replace-renaming ρ (code T))))
        (type-sound T σ))
    tm-rename : {Γ Δ : Con} (σ : Sub Γ Δ)
      (ρ : Fin (M.length (N.rawCon Δ)) → Fin (M.length (N.rawCon Γ)))
      → NS.sub-images (N.rawSub σ) ≡ (λ i → R.var (ρ i)) → (t : Tm Δ)
      → body (subTm t σ) ≡ R.rename ρ (body t)
    tm-rename σ ρ e t = F.normal-equal
      (I.body-normal (N.rawTm (subTm t σ))) (NC.normal-renaming ρ (body t) (I.body-normal (N.rawTm t)))
      (PT.map (λ p → Typing.beta-trans (Typing.beta-sym p)
        (beta-path (cong (λ τ → R.replace τ (body t)) e ∙ replace-renaming ρ (body t))))
        (term-sound t σ))
