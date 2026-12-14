{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedModelLiftLaw where

-- Literal weakening and lifting, proved by their original variable images.
open import PTSPrelude
open import BoundedReduction hiding (app; single)
open import NativeTyping using (Beta; beta-trans; beta-sym)
open import NativeAlgebra using (fin-cases; replace-renaming; beta-pi)
open import NativeInversion using (beta-path)
open import NormalizedFamilies
import NormalizedSubstitution as S
import NormalizedComprehension as N
import NormalizedNaturalModel as M
import NormalizedModelComprehension as C
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT

-- Keep the normal target independent while proving raw image equations.
-- The final instance supplies it and its beta witness by normalization.
module AtTarget {Γ Δ : M.Con} {r : Nat}
  (σ : M.Sub Γ Δ) (A : M.Ty Δ r) (T : M.Ty Γ r)
  (e : ∥ Beta (replace (S.sub-images σ) (term A)) (term T) ∥₁) where
  ΓT : M.Con
  ΓT = M.ext Γ T

  base : M.Sub ΓT Δ
  base = M.comp {ΓT} {Γ} {Δ} σ
    (C.fstS {ΓT} {Γ} {r} {T} (M.id {Γ = ΓT}))

  fresh : M.Tm ΓT
  fresh = C.q {Γ} {r} T

  Guard : Set
  Guard = M.tyOf {ΓT} fresh ≡ (r , M.subTy {ΓT} {Δ} {r} A base)

  derived : Guard → M.Sub ΓT (M.ext Δ A)
  derived p = C.pair {ΓT} {Δ} {r} {A} base fresh p

  native : M.Sub ΓT (M.ext Δ A)
  native = N.lift-normal-target σ (term A) (term T) (typed A) e

  base-image : (i : Fin (M.length Δ))
    → shift (S.sub-images σ i) ≡ S.sub-images base i
  base-image i = normal-equal
    {t = shift (S.sub-images σ i)} {u = S.sub-images base i}
    (N.normal-renaming fsuc (S.sub-images σ i) (S.sub-normal σ i))
    (S.sub-normal base i)
    (PT.map (λ p → beta-trans
      (beta-path (sym (replace-renaming fsuc (S.sub-images σ i)))) p)
      (compose-action-sound {Γ = M.context Δ} {Δ = M.context Γ}
        {Θ = M.context ΓT} (M.wellformed ΓT) σ
        (C.fstS {ΓT} {Γ} {r} {T} (M.id {Γ = ΓT})) (var i)))

  images : (p : Guard) (i : Fin (suc (M.length Δ)))
    → S.sub-images native i ≡ S.sub-images (derived p) i
  images p i = fin-cases
    (λ i → S.sub-images native i ≡ S.sub-images (derived p) i)
    i refl base-image

  lift-as-pair : (p : Guard) → native ≡ derived p
  lift-as-pair p = S.sub-path
    {Γ = M.context (M.ext Δ A)} {Δ = M.context ΓT}
    {σ = native} {τ = derived p} (images p)

  Pi-sub-pair : {b : Nat} (B : M.Ty (M.ext Δ A) b) (p : Guard)
    → M.subTy {Γ} {Δ} (M.Pi {Δ} A B) σ
      ≡ M.Pi {Γ} T (M.subTy {ΓT} {M.ext Δ A} B (derived p))
  Pi-sub-pair {b} B p = nf-path
    {Γ = M.context Γ} {A = U (max (suc r) b)} {t = left} {u = right}
    (normal-equal {t = term left} {u = term right} (normal left) (normal right)
      (PT.rec3 squash₁
        (λ q s t → ∣ beta-trans (beta-sym q) (beta-pi s t) ∣₁)
        (pullTy-sound (M.wellformed Γ) σ (M.Pi {Δ} A B)) e family))
    where
    left : M.Ty Γ (max (suc r) b)
    left = M.subTy {Γ} {Δ} (M.Pi {Δ} A B) σ
    right : M.Ty Γ (max (suc r) b)
    right = M.Pi {Γ} T (M.subTy {ΓT} {M.ext Δ A} B (derived p))
    family : ∥ Beta (replace (liftSubstitution (S.sub-images σ)) (term B))
      (term (M.subTy {ΓT} {M.ext Δ A} B (derived p))) ∥₁
    family = PT.map (λ q → beta-trans
      (beta-path (cong (λ ρ → replace ρ (term B)) (funExt (images p)))) q)
      (pullTy-sound (M.wellformed ΓT) (derived p) B)

-- At this instance native is definitionally C.lift σ A; the theorem is
-- checked once over independent declarations before normalization is supplied.
module Lift {Γ Δ : M.Con} {r : Nat} (σ : M.Sub Γ Δ) (A : M.Ty Δ r) where
  open AtTarget {Γ} {Δ} {r} σ A (M.subTy {Γ} {Δ} {r} A σ)
    (pullTy-sound (M.wellformed Γ) σ A)
    public renaming (lift-as-pair to native-as-pair)

  native-is-lift : native ≡ C.lift {Γ} {Δ} {r} σ A
  native-is-lift = refl

  lift-as-pair : (p : Guard) → C.lift {Γ} {Δ} {r} σ A ≡ derived p
  lift-as-pair p = sym native-is-lift ∙ native-as-pair p
