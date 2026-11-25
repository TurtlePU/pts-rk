{-# OPTIONS --cubical --safe --guardedness #-}
module NominalSValues where

open import PTSPrelude
open import NominalModel using (Model)
open import NominalModelCodes using (CodeLaws)
import NominalTotalDecoder as Decoder
import NominalTotalApplication as Application
import NominalReflexiveProjections as Projections
import NominalAdaptedCodes as Codes
import NominalModelSClassifier as Classifier
import NominalModelApplication as Guarded
import NominalOperations as N
import NominalStructure
import NativeCombinators as Raw

-- A small operation shape prevents dependent guard telescopes from being
-- expanded while the value interface itself is checked.
record Shape : Set₁ where
  field
    Guards : (Γ : N.Con) (a b c : Nat) → Set
    typeOfS : (Γ : N.Con) (a b c : Nat) → Guards Γ a b c → N.Ty Γ (Raw.sRank a b c)

record OrdinaryValues (model : Model) (shape : Shape) : Set where
  private module M = Model model
  field
    S : {Γ : M.Con} (a b c : Nat) → M.Tm Γ
    S-type : {Γ : M.Con} (a b c : Nat) (g : Shape.Guards shape Γ a b c)
      → M.tyOf {Γ} (S {Γ} a b c)
        ≡ (Raw.sRank a b c , Shape.typeOfS shape Γ a b c g)
    S-code : {Γ : M.Con} (a b c : Nat)
      → NominalStructure.body (S {Γ} a b c) ≡ Raw.S a b c

template-shape : (model : Model) (codes : CodeLaws model)
  (application : Guarded.Application model) → Shape
template-shape model codes application = record
  { Guards = λ Γ a b c → Classifier.Template.Guards model codes application Γ a b c
  ; typeOfS = λ Γ a b c g → Classifier.Template.typeOfS model codes application Γ a b c g
  }

-- Only ordinary target operations occur here; no source preservation premise.
module Target (model : Model) (decoder : Decoder.TotalDecoder model)
  (application : Application.TotalApplication model) (codes : CodeLaws model) where
  adapted : Model
  adapted = Projections.Adapt.toModel (Decoder.toModel model decoder)
  adaptedCodes : CodeLaws adapted
  adaptedCodes = Codes.adapt model decoder codes
  adaptedOp : Guarded.Application adapted
  adaptedOp = Application.asApplication (Codes.application model decoder application)
  shape : Shape
  shape = template-shape adapted adaptedCodes adaptedOp

Values : (model : Model) (decoder : Decoder.TotalDecoder model)
  (application : Application.TotalApplication model) (codes : CodeLaws model) → Set
Values model decoder application codes = OrdinaryValues model
  (Target.shape model decoder application codes)

module Values = OrdinaryValues
