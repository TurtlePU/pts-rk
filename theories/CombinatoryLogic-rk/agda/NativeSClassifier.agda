{-# OPTIONS --cubical --safe --guardedness #-}
module NativeSClassifier where
open import PTSPrelude
import NominalOperations as N
import NativeNominalModel as Model
import NativeNominalCodes as Codes
import NativeNominalApplication as Application
import NominalModelSClassifier as Comparison
import NominalStructure
import NormalizedModelAtoms as Atoms
import NativeCombinators as Basis

-- All seven guards and the exact original S classifier, with the actual
-- native operations. No model-law or target-typing premise remains.
module Template (Γ : N.Con) (a b c : Nat) where
  module Checked = Comparison.Template Model.native Codes.native Application.native Γ a b c
  open Checked public using (Guards; typeOfS; comparison; guards)
