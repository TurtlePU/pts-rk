{-# OPTIONS --cubical --safe --guardedness #-}
module NativeFullGraphInputs where

-- The actual original-native parameters of the context-relative source fold.
-- All inputs are independently realized; no source preservation is assumed.
open import PTSPrelude
import NominalModel as Interface
import NativeNominalModel as Native
import NominalIrrelevantPair as Pair
import NominalIrrelevantPairAdapters as Adapt
import NominalTotalDecoder as Decoder
import NativeTotalDecoder as NativeDecoder
import NominalTotalApplication as Application
import NativeTotalApplication as NativeApplication
import NominalReindexingCodes as Reindexing
import NativeReindexingCodes as NativeAction
import NominalTelescopeInstantiation as Instantiation
import NominalCatalogueAtoms as Catalogue
import NativeNominalCatalogue as NativeCatalogue
import NominalClassifierAtoms as Classifier
import NativeNominalClassifiers as NativeClassifier
import NominalKPValues as KP
import NativeKPValues as NativeKP
import NominalModelCodes as Codes
import NativeNominalCodes as NativeCodes
import NominalSConstructor as SConstructor
import NativeSAtom as NativeS
import NativeNominalStages as NativeStages
import NominalOperations as N
import NominalStructure as Structure
import CatalogueStages as St
import NormalizedStageAtoms as StageAtoms
import NativeCatalogueTelescope as StageRaw
import NativeCombinators as Raw

base : Interface.Model
base = Native.native
model : Interface.Model
model = Pair.Adapt.toModel base

decoder : Decoder.TotalDecoder model
decoder = Adapt.Adapt.decoder base NativeDecoder.native
application : Application.TotalApplication model
application = Adapt.Adapt.application base NativeApplication.native
action : Reindexing.Reindexing model
action = record
  { type-sound = Reindexing.Reindexing.type-sound NativeAction.native
  ; term-sound = Reindexing.Reindexing.term-sound NativeAction.native
  }
projection-images : Instantiation.ProjectionImages model
projection-images = Instantiation.with-pair base Instantiation.native-projections
atoms : Catalogue.Atoms model
atoms = subst Catalogue.Atoms (sym (Pair.Adapt.agrees base)) NativeCatalogue.native
classifiers : Classifier.Atoms model
classifiers = subst Classifier.Atoms (sym (Pair.Adapt.agrees base)) NativeClassifier.native
constants : KP.Values model
constants = subst KP.Values (sym (Pair.Adapt.agrees base)) NativeKP.native
codes : Codes.CodeLaws model
codes = Adapt.Adapt.codes base NativeCodes.native

soriginal : {γ : N.Con} (a b c : Nat) → SConstructor.Build.Original model decoder application codes γ a b c
soriginal {γ} a b c = NativeS.Template.original γ a b c
s-code : {γ : N.Con} (a b c : Nat) → Structure.body (fst (soriginal {γ} a b c)) ≡ Raw.S a b c
s-code {γ} a b c = NativeS.Template.code γ a b c

stageOriginal : {γ : N.Con} (s : St.Scheme) → Σ (N.Tm γ)
  (λ t → Interface.Model.tyOf model t ≡ (St.type-rank s , N.ty (StageAtoms.stageType (N.rawCon γ) s)))
stageOriginal {γ} s = NativeStages.original γ s
stage-code : {γ : N.Con} (s : St.Scheme) → Structure.body (fst (stageOriginal {γ} s)) ≡ StageRaw.subject s
stage-code {γ} s = NativeStages.stage-code γ s

native-type : {γ : N.Con} (t : N.Tm γ) → Interface.Model.tyOf model t ≡ N.tyOf t
native-type t = refl
