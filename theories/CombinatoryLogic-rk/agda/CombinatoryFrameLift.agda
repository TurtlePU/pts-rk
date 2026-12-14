{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryFrameLift where

-- Exact point-constructor expansion of the source's derived lifted tuple.
open import PTSPrelude
import StrongCombinatory as C
import CombinatoryRepresentationFrames as Frames
import CombinatoryFrameSubstitution as Substitution

lift : ∀ {Γ Δ a} (σ : C.Sub Γ Δ) (A : C.Ty Δ a)
  (F : Frames.Frame (C.ext Γ (C.subTy A σ)))
  → ((G : Frames.Frame Δ) → Frames.TyGraph A G)
  → ((G : Frames.Frame Γ) → Substitution.Graph σ G)
  → Substitution.Graph (C.lift σ A) F
lift σ A F ta ts = Substitution.pair A (C.comp σ (C.wk (C.subTy A σ)))
  (C.q (C.subTy A σ)) (C.liftType σ A) F ta
  (Substitution.compose σ (C.wk (C.subTy A σ)) F ts
    (Substitution.Extension.first (C.subTy A σ) C.id F (Substitution.identity F)))
  (Substitution.Extension.second (C.subTy A σ) C.id F (Substitution.identity F))
