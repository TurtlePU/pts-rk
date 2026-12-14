{-# OPTIONS --cubical --safe --guardedness #-}
module NativeStageDecoding where
open import PTSPrelude
import CatalogueStages as St
import NativeCatalogueTelescope as T
import NativeNominalStages as A
import NominalOperations as N
import NativeNominalModel as Model
import NativeNominalCodes as Codes
import NominalModelCodes as Laws
import NominalStructure
import NormalizedFamilies as F
import NormalizedNaturalModel as M

open NominalStructure.Structure Model.native
open NominalStructure using (code; body)
open Laws.Laws Model.native Codes.native

abstract
  classifier-guard : (Γ : N.Con) (s : St.Scheme)
    → tyOf (A.stage Γ (St.classifier-code s)) ≡ (zero , universe (St.type-rank s))
  classifier-guard Γ s = A.stage-type Γ (St.classifier-code s)
    ∙ Laws.ranked-code-injective
      (St.type-rank (St.classifier-code s) , A.stageType Γ (St.classifier-code s))
      (zero , universe (St.type-rank s))
      (A.stage-type-code Γ (St.classifier-code s) ∙ T.classifier-type-exact s
        ∙ sym (universe-code (St.type-rank s)))

  decode-classifier : (Γ : N.Con) (s : St.Scheme)
    (p : tyOf (A.stage Γ (St.classifier-code s)) ≡ (zero , universe (St.type-rank s)))
    → El (St.type-rank s) (A.stage Γ (St.classifier-code s)) p ≡ A.stageType Γ s
  decode-classifier Γ s p = cong (N.ty {Γ} {St.type-rank s})
    (F.nf-path {Γ = M.context (N.rawCon Γ)}
      {t = N.rawTy (El (St.type-rank s) (A.stage Γ (St.classifier-code s)) p)}
      {u = N.rawTy (A.stageType Γ s)}
      (El-code (St.type-rank s) (A.stage Γ (St.classifier-code s)) p
        ∙ A.stage-code Γ (St.classifier-code s) ∙ T.classifier-exact s
        ∙ sym (A.stage-type-code Γ s)))

  stage-typed-through-classifier : (Γ : N.Con) (s : St.Scheme)
    (p : tyOf (A.stage Γ (St.classifier-code s)) ≡ (zero , universe (St.type-rank s)))
    → tyOf (A.stage Γ s) ≡ (St.type-rank s , El (St.type-rank s) (A.stage Γ (St.classifier-code s)) p)
  stage-typed-through-classifier Γ s p = A.stage-type Γ s
    ∙ cong (λ D → St.type-rank s , D) (sym (decode-classifier Γ s p))
