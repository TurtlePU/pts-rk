{-# OPTIONS --cubical --safe --guardedness #-}
module NativeReindexingCodes where
open import PTSPrelude
open import NominalReindexingCodes using (Reindexing)
import NativeNominalModel as Native
import NominalOperations as N
import NormalizedNaturalModel as M
import NormalizedFamilies as F

native : Reindexing Native.native
native = record
  { type-sound = λ {Γ} {Δ} {r} T σ → F.pullTy-sound (M.wellformed (N.rawCon Γ)) (N.rawSub σ) (N.rawTy T)
  ; term-sound = λ {Γ} {Δ} t σ → M.subTm-sound {N.rawCon Γ} {N.rawCon Δ} (N.rawTm t) (N.rawSub σ)
  }
