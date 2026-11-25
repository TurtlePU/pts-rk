{-# OPTIONS --cubical --safe --guardedness #-}
module RawContextualApplication where
open import PTSPrelude
import NominalContextualApplication as G
import NominalModelApplication as App
module S = G.Source
import RawNaturalModel as Raw
import LiftNaturalModel as Lift
import NominalOperations as N
import NormalizedNaturalModel as M

module Interpret (raw : Raw.Model) (application : App.Application (Lift.lift raw)) where
  module R = Raw.Model raw
  module Fold = G.Interpret (Lift.lift raw) application
  
  recCon : S.Con → M.Con
  recCon Γ = N.rawCon (Fold.recCon Γ)
  recTy : ∀ {Γ r} → S.Ty Γ r → M.Ty (recCon Γ) r
  recTy A = N.rawTy (Fold.recTy A)
  recTm : ∀ {Γ} → S.Tm Γ → M.Tm (recCon Γ)
  recTm t = N.rawTm (Fold.recTm t)
  recSub : ∀ {Γ Δ} → S.Sub Γ Δ → M.Sub (recCon Γ) (recCon Δ)
  recSub σ = N.rawSub (Fold.recSub σ)
  recRanked : ∀ {Γ} → S.RankedTy Γ → M.RankedTy (recCon Γ)
  recRanked (r , A) = r , recTy A
  
  -- BEGINCONTEXTUALTYPEPRESERVATION
  type-preservation : ∀ {Γ} (t : S.Tm Γ)
    → R.tyOf {recCon Γ} (recTm t) ≡ recRanked (S.tyOf t)
  type-preservation {Γ} t = cong (N.rawRanked {Fold.recCon Γ}) (Fold.type-preservation t)
  
  -- ENDCONTEXTUALTYPEPRESERVATION

  substitution-preservation : ∀ {Γ Δ r} (A : S.Ty Δ r) (σ : S.Sub Γ Δ)
    → recTy (S.subTy A σ) ≡ R.subTy {recCon Γ} {recCon Δ} (recTy A) (recSub σ)
  substitution-preservation A σ = refl
  
  product-naturality : ∀ {Γ Δ a b} (A : S.Ty Δ a) (B : S.Ty (S.ext Δ A) b) (σ : S.Sub Γ Δ)
    → recTy (S.subTy (S.Pi A B) σ)
      ≡ recTy (S.Pi (S.subTy A σ) (S.subTy B (S.lift σ A)))
  product-naturality {Γ} A B σ = cong (recTy {Γ}) (S.Pi-sub A B σ)
