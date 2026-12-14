{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCatalogueNaturality where

-- Actual tuple applications commute with source substitutions. The new
-- sequence retains all ordinary application certificates, including types.
open import PTSPrelude
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Foundations.Prelude using (J)
open import StrongCombinatory hiding (done; step)
open import CombinatoryApplication using (mapAp; app-natural)
open import CombinatoryTransport using (retargetAp; runAp-cong)
open import SCoherence using (fst-natural; snd-natural)
import CatalogueStages as St
open Catalogue using (Telescope; done; step; end; base-sub; TupleSpine; runTuple)

private variable Γ Δ Θ : Con

base-natural : ∀ {n} {rs : St.Ranks n} (T : Telescope Δ rs)
  (σ : Sub Γ (end T)) (τ : Sub Θ Γ)
  → base-sub T (comp σ τ) ≡ comp (base-sub T σ) τ
base-natural done σ τ = refl
base-natural (step A T) σ τ = cong fstS (base-natural T σ τ)
  ∙ fst-natural (base-sub T σ) τ

retargetTuple : ∀ {n} {rs : St.Ranks n} (T : Telescope Δ rs)
  (σ : Sub Γ (end T)) {h h′ : Tm Γ} (ds : TupleSpine T σ h)
  → h ≡ h′ → Σ (TupleSpine T σ h′)
      (λ ds′ → runTuple T σ h ds ≡ runTuple T σ h′ ds′)
retargetTuple T σ {h = h} ds = J
  (λ h′ p → Σ (TupleSpine T σ h′)
    (λ ds′ → runTuple T σ h ds ≡ runTuple T σ h′ ds′)) (ds , refl)

mapTuple : ∀ {n} {rs : St.Ranks n} (T : Telescope Δ rs)
  (σ : Sub Γ (end T)) (h : Tm Γ) (ds : TupleSpine T σ h) (τ : Sub Θ Γ)
  → Σ (TupleSpine T (comp σ τ) (subTm h τ))
      (λ ds′ → subTm (runTuple T σ h ds) τ
        ≡ runTuple T (comp σ τ) (subTm h τ) ds′)
mapTuple done σ h ds τ = tt , refl
mapTuple (step A T) σ h (d , ds) τ =
  (d′ , fst aligned) , snd more ∙ snd aligned
  where
  η = base-sub T σ
  xp : subTm (sndS η) τ ≡ sndS (base-sub T (comp σ τ))
  xp = sym (snd-natural η τ) ∙ cong sndS (sym (base-natural T σ τ))
  d′ : Ap (subTm h τ) (sndS (base-sub T (comp σ τ)))
  d′ = retargetAp (mapAp d τ) refl xp
  hp : subTm (runAp d) τ ≡ runAp d′
  hp = app-natural d τ ∙ runAp-cong (mapAp d τ) d′ refl xp refl
  more = mapTuple T σ (runAp d) ds τ
  aligned = retargetTuple T (comp σ τ) (fst more) hp
