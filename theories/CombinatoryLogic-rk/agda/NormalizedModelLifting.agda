{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedModelLifting where

-- The native normal lift is the common model's derived pairing. All
-- witnesses are arbitrary valid typing guards; no output equation is assumed.
open import PTSPrelude
open import BoundedReduction hiding (app; single)
open import NativeTyping using (Term; Context; extend; WellFormed; beta-trans)
open import NativeAlgebra using (fin-cases; replace-renaming)
open import NativeInversion using (beta-path)
open import NormalizedFamilies
import NormalizedSubstitution as S
import NormalizedComprehension as N
import NormalizedInference as I
import NormalizedNaturalModel as M
import NormalizedModelComprehension as C
import NormalizedModelLogical as L
import Cubical.HITs.PropositionalTruncation as PT

pair-images : {Γ Δ : M.Con} {r : Nat} {A : M.Ty Δ r}
  (σ : M.Sub Γ Δ) (t : M.Tm Γ)
  (p : M.tyOf {Γ} t ≡ (r , M.subTy {Γ} {Δ} A σ)) (i : Fin (suc (M.length Δ)))
  → S.sub-images (C.pair {Γ} {Δ} {A = A} σ t p) i
    ≡ caseFin i (I.body t) (S.sub-images σ)
pair-images σ t p i = refl

-- Prove the image law over arbitrary native contexts, before substituting
-- the model's computed well-formedness and normalized declarations.
projection-image : {m n : Nat} {Γ : Context m} {Δ : Context n}
  (X : Term n) (wf : WellFormed (extend Δ X)) (σ : S.SubNF Γ Δ) (i : Fin m)
  → rename fsuc (S.sub-images σ i)
    ≡ S.sub-images (S.composeNF wf σ (N.projectionNF Δ X)) i
projection-image {Γ = Γ} {Δ} X wf σ i = normal-equal
  {t = rename fsuc (S.sub-images σ i)}
  {u = S.sub-images (S.composeNF wf σ (N.projectionNF Δ X)) i}
  (N.normal-renaming fsuc (S.sub-images σ i) (S.sub-normal σ i))
  (S.sub-normal (S.composeNF wf σ (N.projectionNF Δ X)) i)
  (PT.map (λ p → beta-trans
    (beta-path (sym (replace-renaming fsuc (S.sub-images σ i)))) p)
    (compose-action-sound {Γ = Γ} {Δ = Δ} {Θ = extend Δ X}
      wf σ (N.projectionNF Δ X) (var i)))

module Lift {Γ Δ : M.Con} {r : Nat} (σ : M.Sub Γ Δ) (A : M.Ty Δ r) where
  T : M.Ty Γ r
  T = M.subTy {Γ} {Δ} A σ

  ΓT : M.Con
  ΓT = M.ext Γ T

  base : M.Sub ΓT Δ
  base = M.comp {ΓT} {Γ} {Δ} σ (C.projection {Γ} T)

  fresh : M.Tm ΓT
  fresh = C.q {Γ} T

  Guard : Set
  Guard = M.tyOf {ΓT} fresh ≡ (r , M.subTy {ΓT} {Δ} A base)

  derived : Guard → M.Sub ΓT (M.ext Δ A)
  derived p = C.pair {ΓT} {Δ} {A = A} base fresh p

  lift-as-pair : (p : Guard) → C.lift {Γ} {Δ} σ A ≡ derived p
  lift-as-pair p = S.sub-path
    {Γ = M.context (M.ext Δ A)} {Δ = M.context ΓT}
    {σ = C.lift {Γ} {Δ} σ A} {τ = derived p}
    (λ i → cong (λ images → images i) (C.lift-images {Γ} {Δ} σ A)
      ∙ fin-cases
        (λ i → liftSubstitution (S.sub-images σ) i
          ≡ caseFin i (var fzero) (S.sub-images base)) i refl
        (projection-image {Γ = M.context Δ} {Δ = M.context Γ}
          (term T) (M.wellformed ΓT) σ)
      ∙ sym (pair-images {ΓT} {Δ} {A = A} base fresh p i))

  Pi-sub-pair : {b : Nat} (B : M.Ty (M.ext Δ A) b) (p : Guard)
    → M.subTy {Γ} {Δ} (M.Pi {Δ} A B) σ
      ≡ M.Pi {Γ} T (M.subTy {ΓT} {M.ext Δ A} B (derived p))
  Pi-sub-pair B p = L.Pi-sub {Γ} {Δ} σ A B
    ∙ cong (λ ρ → M.Pi {Γ} T (M.subTy {ΓT} {M.ext Δ A} B ρ)) (lift-as-pair p)
