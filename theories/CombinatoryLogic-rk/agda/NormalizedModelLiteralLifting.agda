{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedModelLiteralLifting where

-- Literal fstS-id weakening, at the common native normal-model interface.
open import PTSPrelude
import NormalizedNaturalModel as M
import NormalizedModelComprehension as C
import NormalizedModelLifting as L
open import Cubical.Foundations.Prelude using (isProp→PathP)

abstract
  -- The extension declaration is independent of the substituted family.
  composed-fst-id : {Γ Δ : M.Con} {r : Nat}
    (σ : M.Sub Γ Δ) (T : M.Ty Γ r)
    → M.comp {M.ext Γ T} {Γ} {Δ} σ
        (C.fstS {M.ext Γ T} {Γ} {r} {T} (M.id {Γ = M.ext Γ T}))
      ≡ M.comp {M.ext Γ T} {Γ} {Δ} σ (C.projection {Γ} {r} T)
  composed-fst-id {Γ} {Δ} {r} σ T i =
    M.comp {M.ext Γ T} {Γ} {Δ} σ (C.fst-id {Γ} {r} T i)

  pair-base-cong : {Γ Δ : M.Con} {r : Nat} (A : M.Ty Δ r)
    (σ τ : M.Sub Γ Δ) (t : M.Tm Γ)
    (p : M.tyOf {Γ} t ≡ (r , M.subTy {Γ} {Δ} {r} A σ))
    (q : M.tyOf {Γ} t ≡ (r , M.subTy {Γ} {Δ} {r} A τ))
    → σ ≡ τ
    → C.pair {Γ} {Δ} {r} {A} σ t p ≡ C.pair {Γ} {Δ} {r} {A} τ t q
  pair-base-cong {Γ} {Δ} {r} A σ τ t p q e i =
    C.pair {Γ} {Δ} {r} {A} (e i) t
      (isProp→PathP
        {B = λ j → M.tyOf {Γ} t ≡ (r , M.subTy {Γ} {Δ} {r} A (e j))}
        (λ j → M.rankedSet {Γ = Γ} (M.tyOf {Γ} t)
          (r , M.subTy {Γ} {Δ} {r} A (e j))) p q i)

  guard-base-cong : {Γ Δ : M.Con} {r : Nat} (A : M.Ty Δ r)
    (σ τ : M.Sub Γ Δ) (t : M.Tm Γ)
    → M.tyOf {Γ} t ≡ (r , M.subTy {Γ} {Δ} {r} A σ)
    → σ ≡ τ → M.tyOf {Γ} t ≡ (r , M.subTy {Γ} {Δ} {r} A τ)
  guard-base-cong {Γ} {Δ} {r} A σ τ t p e =
    p ∙ cong (λ ρ → r , M.subTy {Γ} {Δ} {r} A ρ) e

  Pi-reindex-cong : {Γ Θ : M.Con} {a b : Nat}
    (T : M.Ty Γ a) (B : M.Ty Θ b)
    (σ τ : M.Sub (M.ext Γ T) Θ) → σ ≡ τ
    → M.Pi {Γ} {a} {b} T (M.subTy {M.ext Γ T} {Θ} {b} B σ)
      ≡ M.Pi {Γ} {a} {b} T (M.subTy {M.ext Γ T} {Θ} {b} B τ)
  Pi-reindex-cong {Γ} {Θ} {a} {b} T B σ τ e i =
    M.Pi {Γ} {a} {b} T (M.subTy {M.ext Γ T} {Θ} {b} B (e i))

module Lift {Γ Δ : M.Con} {r : Nat} (σ : M.Sub Γ Δ) (A : M.Ty Δ r) where
  module P = L.Lift {Γ} {Δ} {r} σ A

  base : M.Sub P.ΓT Δ
  base = M.comp {P.ΓT} {Γ} {Δ} σ
    (C.fstS {P.ΓT} {Γ} {r} {P.T} (M.id {Γ = P.ΓT}))

  -- Its inferred type is exactly base ≡ P.base. Inferring the instance
  -- reuses the explicit generic statement without expanding normalized
  -- declarations during a second comparison of its context indices.
  base-path : _
  base-path = composed-fst-id {Γ} {Δ} {r} σ P.T
