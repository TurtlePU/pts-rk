{-# OPTIONS --cubical --safe --guardedness #-}
module NativeApplicationNaturality where
import NativeNominalModel as Model
import NativeNominalApplication as App
import NativeReindexingCodes as Action
import NominalReindexingCodes as Reindexing
import NominalStructure
import NominalApplicationNaturality

-- The ordinary semantic premise is supplied by the actual original native
-- reindexing soundness theorem, independently of any source interpreter.
open NominalApplicationNaturality.Laws Model.native App.native
  (NominalStructure.Structure.subTm Model.native)
  (Reindexing.Reindexing.term-sound Action.native) public
