{-# OPTIONS --cubical --safe --guardedness #-}
module NominalReflexiveProjections where

-- The displayed fold contains reflexive casts at canonical projections.
-- This ordinary model adapter makes that exact computation available to
-- existing finite classifier templates without changing their mathematics.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (substRefl; isProp→PathP)
open import Cubical.Foundations.HLevels using (isPropΠ; isPropImplicitΠ4)
import NominalModel as Interface

module Adapt (model : Interface.Model) where
  module M = Interface.Model model

  fstS : {Γ Δ : M.Con} {r : Nat} {A : M.Ty Δ r} → M.Sub Γ (M.ext Δ A) → M.Sub Γ Δ
  fstS {Γ} {Δ} {r} {A} σ = M.fstS {Γ} {Δ} {r} {A} (subst (M.Sub Γ) refl σ)

  sndS : {Γ Δ : M.Con} {r : Nat} {A : M.Ty Δ r} → M.Sub Γ (M.ext Δ A) → M.Tm Γ
  sndS {Γ} {Δ} {r} {A} σ = M.sndS {Γ} {Δ} {r} {A} (subst (M.Sub Γ) refl σ)

  fst-agrees : {Γ Δ : M.Con} {r : Nat} {A : M.Ty Δ r} (σ : M.Sub Γ (M.ext Δ A))
    → fstS {Γ} {Δ} {r} {A} σ ≡ M.fstS {Γ} {Δ} {r} {A} σ
  fst-agrees {Γ} {Δ} {r} {A} σ = cong (M.fstS {Γ} {Δ} {r} {A}) (substRefl {B = M.Sub Γ} σ)

  snd-agrees : {Γ Δ : M.Con} {r : Nat} {A : M.Ty Δ r} (σ : M.Sub Γ (M.ext Δ A))
    → sndS {Γ} {Δ} {r} {A} σ ≡ M.sndS {Γ} {Δ} {r} {A} σ
  snd-agrees {Γ} {Δ} {r} {A} σ = cong (M.sndS {Γ} {Δ} {r} {A}) (substRefl {B = M.Sub Γ} σ)

  toModel : Interface.Model
  toModel = record model
    { fstS = fstS
    ; sndS = sndS
    ; sndType = λ {Γ} {Δ} {r} {A} σ → M.sndType {Γ} {Δ} {r} {A} (subst (M.Sub Γ) refl σ)
    ; beta-fst = λ {Γ} {Δ} {r} {A} σ t p →
        fst-agrees {Γ} {Δ} {r} {A} (M.pair {Γ} {Δ} {r} {A} σ t p) ∙ M.beta-fst {Γ} {Δ} {r} {A} σ t p
    ; beta-snd = λ {Γ} {Δ} {r} {A} σ t p →
        snd-agrees {Γ} {Δ} {r} {A} (M.pair {Γ} {Δ} {r} {A} σ t p) ∙ M.beta-snd {Γ} {Δ} {r} {A} σ t p
    ; eta-pair = λ {Γ} {Δ} {r} {A} σ →
        M.eta-pair {Γ} {Δ} {r} {A} (subst (M.Sub Γ) refl σ) ∙ substRefl {B = M.Sub Γ} σ
    ; product-sub = λ {Γ} {Δ} {a} {b} A B σ T eq base fresh eb ef p →
        M.product-sub {Γ} {Δ} {a} {b} A B σ T eq base fresh
          (eb ∙ cong (M.comp {M.ext Γ T} {Γ} {Δ} σ)
            (fst-agrees {M.ext Γ T} {Γ} {a} {T} (M.id {M.ext Γ T})))
          (ef ∙ snd-agrees {M.ext Γ T} {Γ} {a} {T} (M.id {M.ext Γ T})) p
    }

  private
    fstAt : I → {Γ Δ : M.Con} {r : Nat} {A : M.Ty Δ r} → M.Sub Γ (M.ext Δ A) → M.Sub Γ Δ
    fstAt i {Γ} {Δ} {r} {A} σ = M.fstS {Γ} {Δ} {r} {A} (substRefl {B = M.Sub Γ} σ i)
    sndAt : I → {Γ Δ : M.Con} {r : Nat} {A : M.Ty Δ r} → M.Sub Γ (M.ext Δ A) → M.Tm Γ
    sndAt i {Γ} {Δ} {r} {A} σ = M.sndS {Γ} {Δ} {r} {A} (substRefl {B = M.Sub Γ} σ i)

    sndLaw : {Γ Δ : M.Con} {r : Nat} {A : M.Ty Δ r} (σ : M.Sub Γ (M.ext Δ A))
      → PathP (λ i → M.tyOf (sndAt i {A = A} σ) ≡ (r , M.subTy A (fstAt i {A = A} σ)))
        (Interface.Model.sndType toModel {A = A} σ) (M.sndType {A = A} σ)
    sndLaw {Γ} {Δ} {r} {A} σ = isProp→PathP
      (λ i → M.rankedSet (M.tyOf (sndAt i {A = A} σ)) (r , M.subTy A (fstAt i {A = A} σ))) _ _

    ProductLaw : I → Set
    ProductLaw i = {Γ Δ : M.Con} {a b : Nat} (A : M.Ty Δ a) (B : M.Ty (M.ext Δ A) b) (σ : M.Sub Γ Δ)
      (T : M.Ty Γ a) → M.subTy A σ ≡ T
      → (base : M.Sub (M.ext Γ T) Δ) (fresh : M.Tm (M.ext Γ T))
      → base ≡ M.comp σ (fstAt i {A = T} M.id)
      → fresh ≡ sndAt i {A = T} M.id
      → (p : M.tyOf fresh ≡ (a , M.subTy A base))
      → M.subTy (M.Pi A B) σ ≡ M.Pi T (M.subTy B (M.pair base fresh p))

    productLaw : PathP ProductLaw (Interface.Model.product-sub toModel) M.product-sub
    productLaw = isProp→PathP
      (λ i → isPropImplicitΠ4 λ Γ Δ a b → isPropΠ λ A → isPropΠ λ B → isPropΠ λ σ →
        isPropΠ λ T → isPropΠ λ eq → isPropΠ λ base → isPropΠ λ fresh →
        isPropΠ λ eb → isPropΠ λ ef → isPropΠ λ p → M.ty-isSet _ _)
      _ _

  -- The adapter is equal as an ordinary model. Operation paths are explicit;
  -- changed law fields are filled using the target carriers' sethood.
  agrees : toModel ≡ model
  agrees i = record model
    { fstS = fstAt i
    ; sndS = sndAt i
    ; sndType = λ σ → sndLaw σ i
    ; beta-fst = λ {Γ} {Δ} {r} {A} σ t p → isProp→PathP
        {B = λ j → fstAt j {A = A} (M.pair σ t p) ≡ σ} (λ j → M.sub-isSet _ _)
        (Interface.Model.beta-fst toModel {Γ} {Δ} {r} {A} σ t p) (M.beta-fst {Γ} {Δ} {r} {A} σ t p) i
    ; beta-snd = λ {Γ} {Δ} {r} {A} σ t p → isProp→PathP
        {B = λ j → sndAt j {A = A} (M.pair σ t p) ≡ t} (λ j → M.tm-isSet _ _)
        (Interface.Model.beta-snd toModel {Γ} {Δ} {r} {A} σ t p) (M.beta-snd {Γ} {Δ} {r} {A} σ t p) i
    ; eta-pair = λ {Γ} {Δ} {r} {A} σ → isProp→PathP
        {B = λ j → M.pair (fstAt j {A = A} σ) (sndAt j {A = A} σ) (sndLaw σ j) ≡ σ}
        (λ j → M.sub-isSet _ _)
        (Interface.Model.eta-pair toModel {Γ} {Δ} {r} {A} σ) (M.eta-pair {Γ} {Δ} {r} {A} σ) i
    ; product-sub = productLaw i
    }
