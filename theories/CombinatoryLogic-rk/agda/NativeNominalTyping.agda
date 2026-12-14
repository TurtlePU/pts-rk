{-# OPTIONS --cubical --safe --guardedness #-}
module NativeNominalTyping where
open import PTSPrelude
import NominalOperations as N
import NativeNominalModel as Native
import NominalModel as Model
import NormalizedNaturalModel as M

At : (Γ : N.Con) {r : Nat} → N.Ty Γ r → Set
At Γ {r} A = Σ (N.Tm Γ) (λ t → Model.Model.tyOf Native.native t ≡ (r , A))

abstract
  guard : {Γ : N.Con} {r : Nat} (A : M.Ty (N.rawCon Γ) r) (t : M.Tm (N.rawCon Γ))
    → M.tyOf {N.rawCon Γ} t ≡ (r , A)
    → Model.Model.tyOf Native.native (N.tm {Γ} t) ≡ (r , N.ty {Γ} {r} A)
  guard {Γ} A t p = cong (N.wrapRanked {Γ}) p

wrap : {Γ : N.Con} {r : Nat} (A : M.Ty (N.rawCon Γ) r)
  → M.TmAt (N.rawCon Γ) A → At Γ (N.ty A)
wrap {Γ} A (t , p) = N.tm t , guard {Γ} A t p
