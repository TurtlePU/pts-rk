{-# OPTIONS --cubical --safe --guardedness #-}
module NativeSAtom where
open import PTSPrelude
import NominalOperations as N
import NativeNominalModel as Model
import NativeNominalCodes as Codes
import NativeNominalApplication as Application
import NativeNominalTyping as Typing
import NativeSClassifier as Classifier
import NominalSAtomTyping as Retype
import NominalStructure
import NormalizedModelAtoms as Atoms
import NativeCombinators as Basis

module Template (Γ : N.Con) (a b c : Nat) where
  module Checked = Classifier.Template Γ a b c
  original : Typing.At Γ (N.ty {Γ} {Basis.sRank a b c} (Atoms.SType (N.rawCon Γ) a b c))
  original = Typing.wrap {Γ} {Basis.sRank a b c}
    (Atoms.SType (N.rawCon Γ) a b c) (Atoms.S (N.rawCon Γ) a b c)
  value : N.Tm Γ
  value = fst original
  original-type = snd original
  module Typed = Retype.Template.Pair Model.native Codes.native Application.native Γ a b c original
  open Typed public using (type-of)
  code : NominalStructure.body value ≡ Basis.S a b c
  code = refl
