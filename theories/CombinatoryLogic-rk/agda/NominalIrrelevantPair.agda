{-# OPTIONS --cubical --safe --guardedness #-}
module NominalIrrelevantPair where

-- The pair guard is recovered from decidable equality on the same native
-- carrier. The operation therefore ignores the supplied proof history
-- judgmentally, while agreeing with the original guarded operation.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (isProp→PathP)
import NominalModel as Interface
import NominalRankedEquality as Equality
import IrrelevantDiscreteEquality as Irrelevant

module Adapt (model : Interface.Model) where
  module M = Interface.Model model

  pair : {Γ Δ : M.Con} {r : Nat} {A : M.Ty Δ r} (σ : M.Sub Γ Δ) (t : M.Tm Γ)
    → .(M.tyOf {Γ} t ≡ (r , M.subTy {Γ} {Δ} A σ)) → M.Sub Γ (M.ext Δ A)
  pair {Γ} {Δ} {r} {A} σ t p = M.pair {Γ} {Δ} {r} {A} σ t
    (Irrelevant.recover-path (Equality.ranked-discrete {Γ}) p)

  history : {Γ Δ : M.Con} {r : Nat} {A : M.Ty Δ r} (σ : M.Sub Γ Δ) (t : M.Tm Γ)
    (p q : M.tyOf {Γ} t ≡ (r , M.subTy {Γ} {Δ} A σ))
    → pair {Γ} {Δ} {r} {A} σ t p ≡ pair {Γ} {Δ} {r} {A} σ t q
  history σ t p q = refl

  abstract
    pair-agrees : {Γ Δ : M.Con} {r : Nat} {A : M.Ty Δ r} (σ : M.Sub Γ Δ) (t : M.Tm Γ)
      (p : M.tyOf {Γ} t ≡ (r , M.subTy {Γ} {Δ} A σ))
      → pair {Γ} {Δ} {r} {A} σ t p ≡ M.pair {Γ} {Δ} {r} {A} σ t p
    pair-agrees {Γ} {Δ} {r} {A} σ t p = cong (M.pair {Γ} {Δ} {r} {A} σ t)
      (Irrelevant.agrees (Equality.ranked-discrete {Γ}) (M.rankedSet {Γ}) p)

  toModel : Interface.Model
  toModel = record model
    { pair = λ {Γ} {Δ} {r} {A} σ t p → pair {Γ} {Δ} {r} {A} σ t p
    ; beta-fst = λ {Γ} {Δ} {r} {A} σ t p → M.beta-fst {Γ} {Δ} {r} {A} σ t
        (Irrelevant.recover-path (Equality.ranked-discrete {Γ}) p)
    ; beta-snd = λ {Γ} {Δ} {r} {A} σ t p → M.beta-snd {Γ} {Δ} {r} {A} σ t
        (Irrelevant.recover-path (Equality.ranked-discrete {Γ}) p)
    ; eta-pair = λ {Γ} {Δ} {r} {A} σ →
        pair-agrees {Γ} {Δ} {r} {A} (M.fstS {A = A} σ) (M.sndS {A = A} σ) (M.sndType {A = A} σ)
        ∙ M.eta-pair {Γ} {Δ} {r} {A} σ
    ; pair-guard-independent = λ {Γ} {Δ} {r} {A} σ t p q → history {Γ} {Δ} {r} {A} σ t p q
    ; pair-comp-with-guard = λ {Γ} {Δ} {Θ} {r} {A} σ t p τ q →
        M.pair-comp-with-guard {Γ} {Δ} {Θ} {r} {A} σ t
          (Irrelevant.recover-path (Equality.ranked-discrete {Δ}) p) τ
          (Irrelevant.recover-path (Equality.ranked-discrete {Γ}) q)
    ; product-sub = λ {Γ} {Δ} {a} {b} A B σ T eq base fresh eb ef p →
        M.product-sub {Γ} {Δ} {a} {b} A B σ T eq base fresh eb ef
          (Irrelevant.recover-path (Equality.ranked-discrete {M.ext Γ T}) p)
    }

  private
    pairAt : I → {Γ Δ : M.Con} {r : Nat} {A : M.Ty Δ r} (σ : M.Sub Γ Δ) (t : M.Tm Γ)
      → M.tyOf {Γ} t ≡ (r , M.subTy {Γ} {Δ} A σ) → M.Sub Γ (M.ext Δ A)
    pairAt i {Γ} {Δ} {r} {A} σ t p = pair-agrees {Γ} {Δ} {r} {A} σ t p i

  -- No carrier or original typing judgment changes. All affected laws are
  -- paths in sets, so the operation agreement lifts to a full Model path.
  agrees : toModel ≡ model
  agrees i = record model
    { pair = pairAt i
    ; beta-fst = λ {Γ} {Δ} {r} {A} σ t p → isProp→PathP
        {B = λ j → M.fstS {Γ} {Δ} {r} {A} (pairAt j {Γ} {Δ} {r} {A} σ t p) ≡ σ}
        (λ j → M.sub-isSet {Γ} {Δ} _ _) (Interface.Model.beta-fst toModel {Γ} {Δ} {r} {A} σ t p)
        (M.beta-fst {Γ} {Δ} {r} {A} σ t p) i
    ; beta-snd = λ {Γ} {Δ} {r} {A} σ t p → isProp→PathP
        {B = λ j → M.sndS {Γ} {Δ} {r} {A} (pairAt j {Γ} {Δ} {r} {A} σ t p) ≡ t}
        (λ j → M.tm-isSet {Γ} _ _) (Interface.Model.beta-snd toModel {Γ} {Δ} {r} {A} σ t p)
        (M.beta-snd {Γ} {Δ} {r} {A} σ t p) i
    ; eta-pair = λ {Γ} {Δ} {r} {A} σ → isProp→PathP
        {B = λ j → pairAt j {Γ} {Δ} {r} {A} (M.fstS {Γ} {Δ} {r} {A} σ) (M.sndS {Γ} {Δ} {r} {A} σ) (M.sndType {Γ} {Δ} {r} {A} σ) ≡ σ}
        (λ j → M.sub-isSet {Γ} {M.ext Δ A} _ _) (Interface.Model.eta-pair toModel {Γ} {Δ} {r} {A} σ)
        (M.eta-pair {Γ} {Δ} {r} {A} σ) i
    ; pair-guard-independent = λ {Γ} {Δ} {r} {A} σ t p q → isProp→PathP
        {B = λ j → pairAt j {Γ} {Δ} {r} {A} σ t p ≡ pairAt j {Γ} {Δ} {r} {A} σ t q}
        (λ j → M.sub-isSet {Γ} {M.ext Δ A} _ _) (Interface.Model.pair-guard-independent toModel {Γ} {Δ} {r} {A} σ t p q)
        (M.pair-guard-independent {Γ} {Δ} {r} {A} σ t p q) i
    ; pair-comp-with-guard = λ {Γ} {Δ} {Θ} {r} {A} σ t p τ q → isProp→PathP
        {B = λ j → M.comp {Γ} {Δ} {M.ext Θ A} (pairAt j {Δ} {Θ} {r} {A} σ t p) τ
          ≡ pairAt j {Γ} {Θ} {r} {A} (M.comp {Γ} {Δ} {Θ} σ τ) (M.subTm {Γ} {Δ} t τ) q}
        (λ j → M.sub-isSet {Γ} {M.ext Θ A} _ _)
        (Interface.Model.pair-comp-with-guard toModel {Γ} {Δ} {Θ} {r} {A} σ t p τ q)
        (M.pair-comp-with-guard {Γ} {Δ} {Θ} {r} {A} σ t p τ q) i
    ; product-sub = λ {Γ} {Δ} {a} {b} A B σ T eq base fresh eb ef p → isProp→PathP
        {B = λ j → M.subTy {Γ} {Δ} {max (suc a) b} (M.Pi {Δ} {a} {b} A B) σ
          ≡ M.Pi {Γ} {a} {b} T (M.subTy {M.ext Γ T} {M.ext Δ A} {b} B
            (pairAt j {M.ext Γ T} {Δ} {a} {A} base fresh p))}
        (λ j → M.ty-isSet {Γ} {max (suc a) b} _ _)
        (Interface.Model.product-sub toModel {Γ} {Δ} {a} {b} A B σ T eq base fresh eb ef p)
        (M.product-sub {Γ} {Δ} {a} {b} A B σ T eq base fresh eb ef p) i
    }

  model-history : {Γ Δ : M.Con} {r : Nat} {A : M.Ty Δ r} (σ : M.Sub Γ Δ) (t : M.Tm Γ)
    (p q : M.tyOf {Γ} t ≡ (r , M.subTy {Γ} {Δ} A σ))
    → Interface.Model.pair toModel {Γ} {Δ} {r} {A} σ t p
      ≡ Interface.Model.pair toModel {Γ} {Δ} {r} {A} σ t q
  model-history σ t p q = refl
