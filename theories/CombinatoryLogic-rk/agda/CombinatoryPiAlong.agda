{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryPiAlong where

-- Reindex a dependent product along a proved equality of its domain.
-- The accompanying substitution is an actual source pair with derived guard.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J)
open import StrongCombinatory
open import SCoherence using (pair-cong)

private variable Γ Δ : Con
private variable a b : Nat

lift-along-guard : (A : Ty Δ a) (σ : Sub Γ Δ) (D : Ty Γ a)
  → subTy A σ ≡ D → tyOf (q D) ≡ (a , subTy A (comp σ (wk D)))
lift-along-guard {a = a} A σ D p = λ i → a ,
  (cong (λ X → subTy X (wk D)) (sym p) ∙ ty-comp A σ (wk D)) i

lift-along : (A : Ty Δ a) (σ : Sub Γ Δ) (D : Ty Γ a)
  → subTy A σ ≡ D → Sub (ext Γ D) (ext Δ A)
lift-along A σ D p = pair (comp σ (wk D)) (q D) (lift-along-guard A σ D p)

lift-along-refl : (A : Ty Δ a) (σ : Sub Γ Δ)
  → lift-along A σ (subTy A σ) refl ≡ lift σ A
lift-along-refl A σ = pair-cong refl refl _ _

Pi-along : (A : Ty Δ a) (B : Ty (ext Δ A) b) (σ : Sub Γ Δ)
  (D : Ty Γ a) (p : subTy A σ ≡ D)
  → Pi D (subTy B (lift-along A σ D p)) ≡ subTy (Pi A B) σ
Pi-along A B σ D p = J
  (λ D p → Pi D (subTy B (lift-along A σ D p)) ≡ subTy (Pi A B) σ)
  (cong (λ τ → Pi (subTy A σ) (subTy B τ)) (lift-along-refl A σ) ∙ sym (Pi-sub A B σ)) p

open import SCoherence using (wk-pair)
open import CombinatoryApplication using (q-pair)
open import CombinatoryLogical using (argument-guard)

argument-along : (A : Ty Δ a) (σ : Sub Γ Δ) (D : Ty Γ a) (p : subTy A σ ≡ D)
  (x : Tm Γ) → tyOf x ≡ (a , D) → tyOf x ≡ (a , subTy A σ)
argument-along {a = a} A σ D p x px = px ∙ λ i → a , sym p i

lift-along-single : (A : Ty Δ a) (σ : Sub Γ Δ) (D : Ty Γ a) (p : subTy A σ ≡ D)
  (x : Tm Γ) (px : tyOf x ≡ (a , D))
  → comp (lift-along A σ D p) (single D x (argument-guard D x px))
    ≡ pair σ x (argument-along A σ D p x px)
lift-along-single A σ D p x px =
  pair-comp-derived (comp σ (wk D)) (q D) (lift-along-guard A σ D p) δ
  ∙ pair-cong
      (assoc σ (wk D) δ ∙ cong (comp σ) (wk-pair id x guard) ∙ id-right σ)
      (q-pair id x guard) _ _
  where
  guard = argument-guard D x px
  δ = single D x guard
