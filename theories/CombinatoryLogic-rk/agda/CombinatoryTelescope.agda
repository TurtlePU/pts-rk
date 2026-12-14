{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryTelescope where

-- Elimination of an actual source function over an arbitrary dependent
-- telescope. This adds no object constructor and assumes no abstraction.
open import PTSPrelude
open import StrongCombinatory hiding (done; step)
open import SCoherence using (fst-natural; mapAt; castAt)
open import CombinatoryLogical using (instantiateAp; instantiate-type)

private
  variable
    Γ Δ Θ Ξ : Con
    a b : Nat

data Telescope (Γ : Con) : Con → Set where
  done : Telescope Γ Γ
  bind : {a : Nat} (A : Ty Γ a) {Δ : Con}
    → Telescope (ext Γ A) Δ → Telescope Γ Δ

rank : Telescope Γ Δ → Nat → Nat
rank done b = b
rank (bind {a = a} A L) b = max (suc a) (rank L b)

PiTel : (L : Telescope Γ Δ) → Ty Δ b → Ty Γ (rank L b)
PiTel done B = B
PiTel (bind A L) B = Pi A (PiTel L B)

-- The entire tuple is a genuine source substitution; these projections
-- recover its prefix in the base context of the telescope.
prefix : (L : Telescope Γ Δ) → Sub Θ Δ → Sub Θ Γ
prefix done θ = θ
prefix (bind A L) θ = fstS (prefix L θ)

prefix-natural : (L : Telescope Γ Δ) (θ : Sub Θ Δ) (τ : Sub Ξ Θ)
  → prefix L (comp θ τ) ≡ comp (prefix L θ) τ
prefix-natural done θ τ = refl
prefix-natural (bind A L) θ τ = cong fstS (prefix-natural L θ τ)
  ∙ fst-natural (prefix L θ) τ

projection : (L : Telescope Γ Δ) → Sub Δ Γ
projection L = prefix L id

prefix-projection : (L : Telescope Γ Δ) (θ : Sub Θ Δ)
  → prefix L θ ≡ comp (projection L) θ
prefix-projection L θ = cong (prefix L) (sym (id-left θ))
  ∙ prefix-natural L id θ

-- Each step derives the actual application guard and then uses pair eta
-- to recover the supplied substitution, so no caller provides a result path.
evaluate : (L : Telescope Γ Δ) (B : Ty Δ b) (θ : Sub Θ Δ)
  → TmAt Θ (subTy (PiTel L B) (prefix L θ))
  → TmAt Θ (subTy B θ)
evaluate done B θ f = f
evaluate (bind {a = a} A L) B θ (f , pf) = evaluate L B θ (runAp d , result)
  where
  η = prefix L θ
  σ = fstS η
  d : Ap f (sndS η)
  d = instantiateAp σ A (PiTel L B) f (sndS η) pf (sndType η)
  result : tyOf (runAp d) ≡ (rank L _ , subTy (PiTel L B) η)
  result = instantiate-type σ A (PiTel L B) f (sndS η) pf (sndType η)
    ∙ λ i → rank L _ , subTy (PiTel L B) (eta-pair η i)

-- Opening at the telescope's own variables is a specialization of evaluate.
openTel : (L : Telescope Γ Δ) (B : Ty Δ b)
  → TmAt Γ (PiTel L B) → TmAt Δ B
openTel L B f = castAt (ty-id B) (evaluate L B id (mapAt (projection L) f))
