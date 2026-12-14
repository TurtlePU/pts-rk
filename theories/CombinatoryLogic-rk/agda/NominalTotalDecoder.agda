{-# OPTIONS --cubical --safe --guardedness #-}
module NominalTotalDecoder where

open import PTSPrelude
open import NominalModel using (Model)

-- The computational field has no proof argument.  Agreement is required only
-- on the ordinary universe fibre, and preserves every original guarded use.
record TotalDecoder (m : Model) : Set where
  private module M = Model m
  field
    decode : {Γ : M.Con} (r : Nat) → M.Tm Γ → M.Ty Γ r
    agrees : {Γ : M.Con} (r : Nat) (t : M.Tm Γ)
      (p : M.tyOf {Γ} t ≡ (zero , M.universe {Γ} r))
      → decode {Γ} r t ≡ M.El {Γ} r t p

module Adapt (m : Model) (d : TotalDecoder m) where
  private
    module M = Model m
    module D = TotalDecoder d

  abstract
    decoded-univ : {Γ : M.Con} (r : Nat)
      → D.decode {Γ} zero (M.univ {Γ} r) ≡ M.universe {Γ} r
    decoded-univ {Γ} r = D.agrees {Γ} zero (M.univ {Γ} r)
      (M.univ-type {Γ} r) ∙ M.El-univ {Γ} r

    decoded-sub : {Γ Δ : M.Con} (σ : M.Sub Γ Δ) (r : Nat) (t : M.Tm Δ)
      (p : M.tyOf {Δ} t ≡ (zero , M.universe {Δ} r))
      (q : M.tyOf {Γ} (M.subTm {Γ} {Δ} t σ) ≡ (zero , M.universe {Γ} r))
      → M.subTy {Γ} {Δ} (D.decode {Δ} r t) σ
        ≡ D.decode {Γ} r (M.subTm {Γ} {Δ} t σ)
    decoded-sub {Γ} {Δ} σ r t p q =
      cong (λ A → M.subTy {Γ} {Δ} {r} A σ) (D.agrees {Δ} r t p)
      ∙ M.El-sub {Γ} {Δ} σ r t p q
      ∙ sym (D.agrees {Γ} r (M.subTm {Γ} {Δ} t σ) q)

  model : Model
  model = record m
    { El = λ {Γ} r t _ → D.decode {Γ} r t
    ; El-univ = decoded-univ
    ; El-sub = decoded-sub
    }

toModel : (m : Model) → TotalDecoder m → Model
toModel = Adapt.model

-- In the adapted target El ignores guard proofs by computation, even when
-- the carrier model and the decoder are abstract variables.
guard-independent : (m : Model) (d : TotalDecoder m) {Γ : Model.Con m}
  (r : Nat) (t : Model.Tm m Γ)
  (p q : Model.tyOf m {Γ} t ≡ (zero , Model.universe m {Γ} r))
  → Model.El (toModel m d) {Γ} r t p ≡ Model.El (toModel m d) {Γ} r t q
guard-independent m d r t p q = refl
