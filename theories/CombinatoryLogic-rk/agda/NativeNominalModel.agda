{-# OPTIONS --cubical --safe --guardedness #-}
module NativeNominalModel where
import NominalModel
import RawNaturalModelNative
import LiftNaturalModel

-- Transparent realization by the original normal-form native model.
native : NominalModel.Model
native = LiftNaturalModel.lift RawNaturalModelNative.native
