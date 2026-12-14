{-# OPTIONS --cubical --safe --guardedness #-}
module NativeNominalClassifiers where
open import PTSPrelude
import NominalClassifierAtoms as Interface
import NativeNominalModel as Model
import NativeNominalTyping as Typing
import NominalOperations as N
import NormalizedCatalogueClassifiers as A
import NormalizedNaturalModel as M
import CatalogueBasis as B

native : Interface.Atoms Model.native
native = record
  { classifier = λ {Γ} h → N.tm (fst (A.classifier (N.rawCon Γ) h))
  ; classifier-type = λ {Γ} h → Typing.guard {Γ} {zero}
      (M.universe {N.rawCon Γ} (B.rank h))
      (fst (A.classifier (N.rawCon Γ) h)) (snd (A.classifier (N.rawCon Γ) h))
  ; classifier-code = λ {Γ} h → A.classifier-code (N.rawCon Γ) h
  }
