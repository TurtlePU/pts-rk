{-# OPTIONS --cubical --safe --guardedness #-}
module NativeSubstitutionImages where
open import PTSPrelude
import NominalSubstitutionImages as S
import NativeNominalModel as Native
import NominalOperations as N
import NormalizedNaturalModel as M
import NormalizedFamilies as F
import BoundedReduction as R

native : S.Actions Native.native
native = record
  { identity = refl
  ; pairing = λ {Γ} {Δ} {r} {A} σ t p → refl
  ; composition = λ {Γ} {Δ} {Θ} σ τ i → F.compose-action-sound
      {Γ = M.context (N.rawCon Θ)} {Δ = M.context (N.rawCon Δ)} {Θ = M.context (N.rawCon Γ)}
      (M.wellformed (N.rawCon Γ)) (N.rawSub σ) (N.rawSub τ) (R.var i)
  }
