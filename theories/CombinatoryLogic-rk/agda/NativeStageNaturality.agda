{-# OPTIONS --cubical --safe --guardedness #-}
module NativeStageNaturality where
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import NominalStructure using (body; code)
open import NativeTyping using (beta-trans; beta-sym)
open import NativeInversion using (beta-path)
import Cubical.HITs.PropositionalTruncation as PT
import NativeNominalModel as Model
import NativeReindexingCodes as Action
import NominalReindexingCodes as Reindexing
import NominalStructure
import NominalOperations as N
import NativeNominalStages as A
import NativeCatalogueTelescope as T
import CatalogueStages as St
import BoundedReduction as R
import NormalizedNaturalModel as M
import NormalizedInference as I
import NormalizedFamilies as F
import NormalizedSubstitution as Sub
open NominalStructure.Structure Model.native
open Reindexing.Reindexing Action.native

abstract
  classifier-replace : ∀ {m n} (σ : Fin m → R.Raw Nat n) (s : St.Scheme)
    → T.declared-type s ≡ R.replace σ (T.declared-type s)
  classifier-replace σ s = sym (T.classifier-exact s)
    ∙ T.subject-replace σ (St.classifier-code s) ∙ cong (R.replace σ) (T.classifier-exact s)

  stage-natural : {Γ Δ : Con} (σ : Sub Γ Δ) (s : St.Scheme)
    → subTm (A.stage Δ s) σ ≡ A.stage Γ s
  stage-natural {Γ} {Δ} σ s = cong (N.tm {Γ})
    (I.tm-path {Γ = M.context (N.rawCon Γ)}
      {t = N.rawTm (subTm (A.stage Δ s) σ)} {u = N.rawTm (A.stage Γ s)}
      (F.normal-equal (I.body-normal (N.rawTm (subTm (A.stage Δ s) σ)))
        (I.body-normal (N.rawTm (A.stage Γ s)))
        (PT.map (λ p → beta-trans (beta-sym p)
          (beta-path (sym (T.subject-replace (Sub.sub-images (N.rawSub σ)) s))))
          (term-sound (A.stage Δ s) σ))))

  stageType-natural : {Γ Δ : Con} (σ : Sub Γ Δ) (s : St.Scheme)
    → subTy (A.stageType Δ s) σ ≡ A.stageType Γ s
  stageType-natural {Γ} {Δ} σ s = cong (N.ty {Γ} {St.type-rank s})
    (F.nf-path {Γ = M.context (N.rawCon Γ)}
      {t = N.rawTy (subTy (A.stageType Δ s) σ)} {u = N.rawTy (A.stageType Γ s)}
      (F.normal-equal (F.normal (N.rawTy (subTy (A.stageType Δ s) σ)))
        (F.normal (N.rawTy (A.stageType Γ s)))
        (PT.map (λ p → beta-trans (beta-sym p)
          (beta-path (sym (classifier-replace (Sub.sub-images (N.rawSub σ)) s))))
          (type-sound (A.stageType Δ s) σ))))
