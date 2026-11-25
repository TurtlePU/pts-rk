{-# OPTIONS --cubical --safe --guardedness #-}
module NativeStageAtoms where
open import PTSPrelude
import NominalOperations as N
import NominalStructure
import NativeNominalModel as Model
import NativeNominalCodes as Codes
import NativeNominalApplication as Application
import NativeNominalStages as A
import NominalCatalogueStages as Comparison
import CatalogueStages as St

module Template (Γ : N.Con) where
  module Checked = Comparison.Stages Model.native Codes.native Application.native Γ
  open Checked public using (Guard; scheme-type)
  stage : (s : St.Scheme) → N.Tm Γ
  stage = A.stage Γ
  abstract
    type-of : (s : St.Scheme) (g : Guard s)
      → NominalStructure.Structure.tyOf Model.native (stage s) ≡ (St.type-rank s , scheme-type s g)
    type-of s g = A.stage-type Γ s
      ∙ cong (λ D → St.type-rank s , D) (sym (Checked.scheme-type-agrees s g))
