{-# OPTIONS --cubical --safe --guardedness #-}
module NominalContextProduct where

open import PTSPrelude
open import Agda.Primitive using (lzero)
open import Cubical.Foundations.Prelude using (substRefl)
open import Cubical.Foundations.HLevels using (hProp)
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
import DisplayedImages as Image
import NominalModel as Interface
import NominalContextualApplication as Existing

-- A canonical context view carries a reflexive context path.  Retain its
-- literal transport in the lifting, and discharge it by ordinary substRefl.
module Product (model : Interface.Model) where
  module M = Interface.Model model
  module Base = Existing.ModelInterpret model
  module H = Base.Graph Base.standard
  module Path {γ δ : M.Con} {a b : Nat}
    (A : M.Ty δ a) (R : M.Ty δ a → hProp lzero)
    (h : fst (R A)) (unique : Image.Functional R)
    (B : M.Ty (M.ext δ A) b) (σ : M.Sub γ δ) where
    T = M.subTy {γ} {δ} A σ
    Ω = M.ext γ T
    id′ = subst (M.Sub Ω) (sym refl) (M.id {Ω})
    weak = M.fstS {Ω} {γ} {a} {T} id′
    fresh = M.sndS {Ω} {γ} {a} {T} id′
    module Lift = H.ProductLift {γ} {δ} {Ω} {a} A R h unique σ weak fresh
      (H.action-variable-graph {Ω} {γ} {a} T
        (Image.Image R (λ U → M.subTy {γ} {δ} U σ)) ∣ A , h , refl ∣₁ id′)
    open H.ProductPath {γ} {δ} {a} {b} A B σ T refl Lift.base fresh
      (cong (λ ν → M.comp {Ω} {γ} {δ} σ (M.fstS {Ω} {γ} {a} {T} ν))
        (substRefl {B = M.Sub Ω} (M.id {Ω})))
      (cong (M.sndS {Ω} {γ} {a} {T}) (substRefl {B = M.Sub Ω} (M.id {Ω})))
      Lift.guard public
