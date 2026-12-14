{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryLiteralImageNaturality where

-- A literal I/K/S image remains an image after source substitution. The
-- same raw pattern is interpreted in the reindexed environment.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import StrongCombinatory as C
import CatalogueStages as St
import CombinatoryRepNaturality as Rep
import CombinatoryApplication as Application
import SCoherence as Coherence

abstract-type-substitution : ∀ {Γ Δ a} (D : C.Ty Γ a)
  (T : C.RankedTy (C.ext Γ D)) (σ : C.Sub Δ Γ)
  → C.subRanked (C.abstractType D T) σ
    ≡ C.abstractType (C.subTy D σ) (C.subRanked T (C.lift σ D))
abstract-type-substitution {a = a} D (b , E) σ i = max (suc a) b , C.Pi-sub D E σ i

environment : ∀ {n Γ Δ a} (ν : Fin n → C.Tm Γ) (D : C.Ty Γ a) (σ : C.Sub Δ Γ)
  → Rep.reindex-env (C.extendEnv ν D) (C.lift σ D)
    ≡ C.extendEnv (Rep.reindex-env ν σ) (C.subTy D σ)
environment {n} {Γ} {Δ} {a} ν D σ = funExt (λ i → St.fin-cases
  (λ i → Rep.reindex-env (C.extendEnv ν D) (C.lift σ D) i
    ≡ C.extendEnv (Rep.reindex-env ν σ) (C.subTy D σ) i) i newest older)
  where
  D′ : C.Ty Δ a
  D′ = C.subTy D σ
  newest : C.subTm (C.q D) (C.lift σ D) ≡ C.q D′
  newest = Application.q-pair (C.comp σ (C.wk D′)) (C.q D′) (C.liftType σ D)
  older : (j : Fin n)
    → C.subTm (C.subTm (ν j) (C.wk D)) (C.lift σ D)
      ≡ C.subTm (C.subTm (ν j) σ) (C.wk D′)
  older j = C.tm-comp (ν j) (C.wk D) (C.lift σ D)
    ∙ cong (C.subTm (ν j)) (Coherence.wk-pair (C.comp σ (C.wk D′)) (C.q D′) (C.liftType σ D))
    ∙ sym (C.tm-comp (ν j) σ (C.wk D′))

natural : ∀ {Γ Δ a} {D : C.Ty Γ a} {f : C.Tm Γ} {b : C.Tm (C.ext Γ D)}
  → C.LiteralImage D f b → (σ : C.Sub Δ Γ)
  → C.LiteralImage (C.subTy D σ) (C.subTm f σ) (C.subTm b (C.lift σ D))
natural {a = a} {D = D} (C.literal-image ν A F B u f b rA pA eA rF rB image p) σ =
  C.literal-image (Rep.reindex-env ν σ) A F B (C.subTm u σ) (C.subTm f σ)
    (C.subTm b (C.lift σ D)) (Rep.natural rA σ) (C.El-sub-guard a u pA σ)
    (sym (C.El-sub-derived a u pA σ) ∙ cong (λ D → C.subTy D σ) eA)
    (Rep.natural rF σ)
    (subst (λ ν′ → C.Rep ν′ B (C.subTm b (C.lift σ D))) (environment ν D σ)
      (Rep.natural rB (C.lift σ D))) image
    (cong (λ T → C.subRanked T σ) p ∙ abstract-type-substitution D (C.tyOf b) σ)
