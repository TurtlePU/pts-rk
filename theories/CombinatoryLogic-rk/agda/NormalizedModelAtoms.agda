{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedModelAtoms where

-- Exact native realizations in the common normal-model interface.
-- These are semantic atoms, not yet a recursor from Combinatory.agda.
open import PTSPrelude
open import BoundedReduction
open import NativeTyping using (Beta; beta-sym; beta-trans)
open import NativeInversion using (beta-path)
open import NormalizedFamilies
import NativeCombinators as C
import NormalizedNaturalModel as M
import NormalizedInference as I
import Cubical.HITs.PropositionalTruncation as PT

-- BEGINNORMALMODELATOMS
KType : (Γ : M.Con) (a b : Nat) → M.Ty Γ (C.kRank a b)
KType Γ = C.K-typeNF (M.context Γ)

PType : (Γ : M.Con) (a b : Nat) → M.Ty Γ (suc (suc a))
PType Γ = C.P-typeNF (M.context Γ)

SType : (Γ : M.Con) (a b c : Nat) → M.Ty Γ (C.sRank a b c)
SType Γ = C.S-typeNF (M.context Γ)

K : (Γ : M.Con) (a b : Nat) → M.TmAt Γ (KType Γ a b)
K Γ a b = M.embedAt {Γ = Γ} (KType Γ a b) (C.K-NF (M.context Γ) a b)

P : (Γ : M.Con) (a b : Nat) → M.TmAt Γ (PType Γ a b)
P Γ a b = M.embedAt {Γ = Γ} (PType Γ a b) (C.P-NF (M.context Γ) a b)

S : (Γ : M.Con) (a b c : Nat) → M.TmAt Γ (SType Γ a b c)
S Γ a b c = M.embedAt {Γ = Γ} (SType Γ a b c) (C.S-NF (M.context Γ) a b c)
-- ENDNORMALMODELATOMS

-- The stored subjects are the exact annotated realizations, definitionally.
K-code : (Γ : M.Con) (a b : Nat) → I.body (fst (K Γ a b)) ≡ C.K a b
K-code Γ a b = refl

P-code : (Γ : M.Con) (a b : Nat) → I.body (fst (P Γ a b)) ≡ C.P a b
P-code Γ a b = refl

S-code : (Γ : M.Con) (a b c : Nat) → I.body (fst (S Γ a b c)) ≡ C.S a b c
S-code Γ a b c = refl

private
  type-natural : {Γ Δ : M.Con} {r : Nat}
    (A : M.Ty Δ r) (A′ : M.Ty Γ r) (σ : M.Sub Γ Δ)
    → raw-act σ (term A) ≡ term A′ → M.subTy {Γ} {Δ} A σ ≡ A′
  type-natural {Γ} {Δ} A A′ σ e = nf-path
    (normal-equal {t = term (M.subTy {Γ} {Δ} A σ)} {u = term A′}
      (normal (M.subTy {Γ} {Δ} A σ)) (normal A′)
      (PT.map (λ p → beta-trans (beta-sym p) (beta-path e))
        (pullTy-sound (M.wellformed Γ) σ A)))

  term-natural : {Γ Δ : M.Con}
    (t : M.Tm Δ) (u : M.Tm Γ) (σ : M.Sub Γ Δ)
    → raw-act σ (I.body t) ≡ I.body u → M.subTm {Γ} {Δ} t σ ≡ u
  term-natural {Γ} {Δ} t u σ e = I.tm-path
    (normal-equal {t = I.body (M.subTm {Γ} {Δ} t σ)} {u = I.body u}
      (I.body-normal (M.subTm {Γ} {Δ} t σ)) (I.body-normal u)
      (PT.map (λ p → beta-trans (beta-sym p) (beta-path e))
        (M.subTm-sound {Γ} {Δ} t σ)))

-- Naturality is a proved path of normal objects, not an extra equation.
KType-natural : {Γ Δ : M.Con} (σ : M.Sub Γ Δ) (a b : Nat)
  → M.subTy {Γ} {Δ} (KType Δ a b) σ ≡ KType Γ a b
KType-natural {Γ} {Δ} σ a b = type-natural {Γ} {Δ}
  (KType Δ a b) (KType Γ a b) σ refl

PType-natural : {Γ Δ : M.Con} (σ : M.Sub Γ Δ) (a b : Nat)
  → M.subTy {Γ} {Δ} (PType Δ a b) σ ≡ PType Γ a b
PType-natural {Γ} {Δ} σ a b = type-natural {Γ} {Δ}
  (PType Δ a b) (PType Γ a b) σ refl

SType-natural : {Γ Δ : M.Con} (σ : M.Sub Γ Δ) (a b c : Nat)
  → M.subTy {Γ} {Δ} (SType Δ a b c) σ ≡ SType Γ a b c
SType-natural {Γ} {Δ} σ a b c = type-natural {Γ} {Δ}
  (SType Δ a b c) (SType Γ a b c) σ refl

K-natural : {Γ Δ : M.Con} (σ : M.Sub Γ Δ) (a b : Nat)
  → M.subTm {Γ} {Δ} (fst (K Δ a b)) σ ≡ fst (K Γ a b)
K-natural {Γ} {Δ} σ a b = term-natural {Γ} {Δ}
  (fst (K Δ a b)) (fst (K Γ a b)) σ refl

P-natural : {Γ Δ : M.Con} (σ : M.Sub Γ Δ) (a b : Nat)
  → M.subTm {Γ} {Δ} (fst (P Δ a b)) σ ≡ fst (P Γ a b)
P-natural {Γ} {Δ} σ a b = term-natural {Γ} {Δ}
  (fst (P Δ a b)) (fst (P Γ a b)) σ refl

S-natural : {Γ Δ : M.Con} (σ : M.Sub Γ Δ) (a b c : Nat)
  → M.subTm {Γ} {Δ} (fst (S Δ a b c)) σ ≡ fst (S Γ a b c)
S-natural {Γ} {Δ} σ a b c = term-natural {Γ} {Δ}
  (fst (S Δ a b c)) (fst (S Γ a b c)) σ refl
