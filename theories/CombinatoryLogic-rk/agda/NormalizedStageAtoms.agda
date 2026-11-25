{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedStageAtoms where
open import PTSPrelude
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
import CatalogueStages as St
import NativeCatalogueTelescope as T
import NativeStageNormality as Normal
import NormalizedFamilies as F
import NormalizedNaturalModel as M
import NormalizedInference as I

stageType : (Γ : M.Con) (s : St.Scheme) → M.Ty Γ (St.type-rank s)
stageType Γ s = F.normal-at (T.declared-type s) (Normal.type-normal s)
  ∣ T.scheme-sorted (M.context Γ) s ∣₁

stage : (Γ : M.Con) (s : St.Scheme) → M.TmAt Γ (stageType Γ s)
stage Γ s = M.embedAt {Γ = Γ} (stageType Γ s)
  (F.normal-at (T.subject s) (Normal.subject-normal s) ∣ T.scheme-typed (M.context Γ) s ∣₁)

stage-code : (Γ : M.Con) (s : St.Scheme) → I.body (fst (stage Γ s)) ≡ T.subject s
stage-code Γ s = refl
stage-type-code : (Γ : M.Con) (s : St.Scheme) → F.term (stageType Γ s) ≡ T.declared-type s
stage-type-code Γ s = refl
