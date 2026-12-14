{-# OPTIONS --cubical --safe --guardedness #-}
module NominalCanonicalS where

-- Canonical guard proofs and their comparison stay behind one proof interface;
-- the finite type family itself remains the original transparent template.
open import PTSPrelude
import NominalModel as Model
import NominalModelCodes as Codes
import NominalModelApplication as Application
import NominalSValues as Values
import NominalModelSClassifier as Template
import NominalOperations as N
import NormalizedModelAtoms as Atoms
import NativeCombinators as Raw

record Canonical (shape : Values.Shape) : Set where
  field
    guards : (Γ : N.Con) (a b c : Nat) → Values.Shape.Guards shape Γ a b c
    comparison : (Γ : N.Con) (a b c : Nat) (g : Values.Shape.Guards shape Γ a b c)
      → Values.Shape.typeOfS shape Γ a b c g
        ≡ N.ty {Γ} {Raw.sRank a b c} (Atoms.SType (N.rawCon Γ) a b c)

abstract
  canonical : (model : Model.Model) (codes : Codes.CodeLaws model)
    (application : Application.Application model)
    → Canonical (Values.template-shape model codes application)
  canonical model codes application = record
    { guards = λ Γ a b c → Template.Template.guards model codes application Γ a b c
    ; comparison = λ Γ a b c g → Template.Template.comparison model codes application Γ a b c g
    }
