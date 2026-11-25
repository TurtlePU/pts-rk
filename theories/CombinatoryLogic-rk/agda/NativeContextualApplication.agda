{-# OPTIONS --cubical --safe --guardedness #-}
module NativeContextualApplication where
import RawContextualApplication as G
import RawNaturalModelNative as Model
import NativeNominalApplication as App
module S = G.S
module Native = G.Interpret Model.native App.native
open Native public
