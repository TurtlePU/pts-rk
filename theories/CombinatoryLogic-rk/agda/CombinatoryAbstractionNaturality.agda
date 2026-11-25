{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryAbstractionNaturality where

-- This is restricted image congruence, not eta for arbitrary functions.
open import PTSPrelude
import Cubical.HITs.PropositionalTruncation as Trunc
import StrongCombinatory as C
import CombinatoryQuotientAbstraction as Q
import CombinatoryLiteralImageNaturality as Image

natural : ∀ {Γ Δ a} (D : C.Ty Γ a) (b : C.Tm (C.ext Γ D)) (σ : C.Sub Δ Γ)
  → C.subTm (Q.abstraction D b) σ
    ≡ Q.abstraction (C.subTy D σ) (C.subTm b (C.lift σ D))
natural D b σ = Trunc.rec2 (C.setTm _ _) (λ left right → C.image-xi left right refl)
  (Trunc.map (λ p → Image.natural p σ) (Q.literal D b))
  (Q.literal (C.subTy D σ) (C.subTm b (C.lift σ D)))
