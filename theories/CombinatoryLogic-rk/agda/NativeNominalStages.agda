{-# OPTIONS --cubical --safe --guardedness #-}
module NativeNominalStages where
open import PTSPrelude
import CatalogueStages as St
import NativeCatalogueTelescope as T
import NormalizedStageAtoms as A
import NominalOperations as N
import NativeNominalTyping as Typing
import NativeNominalModel as Model
import NominalStructure

stageType : (Γ : N.Con) (s : St.Scheme) → N.Ty Γ (St.type-rank s)
stageType Γ s = N.ty (A.stageType (N.rawCon Γ) s)

original : (Γ : N.Con) (s : St.Scheme) → Typing.At Γ (stageType Γ s)
original Γ s = Typing.wrap {Γ} {St.type-rank s} (A.stageType (N.rawCon Γ) s) (A.stage (N.rawCon Γ) s)

stage : (Γ : N.Con) (s : St.Scheme) → N.Tm Γ
stage Γ s = fst (original Γ s)

stage-type : (Γ : N.Con) (s : St.Scheme)
  → NominalStructure.Structure.tyOf Model.native (stage Γ s) ≡ (St.type-rank s , stageType Γ s)
stage-type Γ s = snd (original Γ s)

stage-code : (Γ : N.Con) (s : St.Scheme) → NominalStructure.body (stage Γ s) ≡ T.subject s
stage-code Γ s = refl
stage-type-code : (Γ : N.Con) (s : St.Scheme) → NominalStructure.code (stageType Γ s) ≡ T.declared-type s
stage-type-code Γ s = refl
