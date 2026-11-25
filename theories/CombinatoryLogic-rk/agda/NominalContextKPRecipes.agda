{-# OPTIONS --cubical --safe --guardedness #-}
module NominalContextKPRecipes where
open import PTSPrelude
import NominalModel as Interface
import NominalTotalDecoder as Decoder
import NominalContextAtomRecipes as A
import NominalKPTypes as KP
import NativeCombinators as Raw

module Recipes (model : Interface.Model) (decoder : Decoder.TotalDecoder model) where
  module M = Interface.Model model
  module Atom = A.Recipes model decoder
  Weakening : Set
  Weakening = {Γ : M.Con} {r : Nat} (T : M.Ty Γ r) → M.Sub (M.ext Γ T) Γ
  Variables : Set
  Variables = {Γ : M.Con} (a : Nat) → M.Ty (M.ext Γ (M.universe {Γ} a)) a

  module Shape (W : Weakening) (V : Variables) where
    module K (Γ : M.Con) (a b : Nat) where
      ΓA = M.ext Γ (M.universe {Γ} a)
      ΓAB = M.ext ΓA (M.universe {ΓA} b)
      A₁ : M.Ty ΓAB a
      A₁ = M.subTy (V {Γ} a) (W (M.universe {ΓA} b))
      B₂ : M.Ty (M.ext ΓAB A₁) b
      B₂ = M.subTy (V {ΓA} b) (W A₁)
      result : M.Ty (M.ext (M.ext ΓAB A₁) B₂) a
      result = M.subTy (M.subTy A₁ (W A₁)) (W B₂)
      type : M.Ty Γ (Raw.kRank a b)
      type = M.Pi (M.universe a) (M.Pi (M.universe b) (M.Pi A₁ (M.Pi B₂ result)))
    KType : {Γ : M.Con} (a b : Nat) → M.Ty Γ (Raw.kRank a b)
    KType {Γ} = K.type Γ
    PType : {Γ : M.Con} (a b : Nat) → M.Ty Γ (suc (suc a))
    PType a b = M.Pi (M.universe a)
      (M.Pi (M.Pi (V a) (M.universe b)) (M.universe (max (suc a) b)))

  open Shape Atom.weak Atom.varEl public using (KType; PType)
  abstract
    K-agrees : {Γ : M.Con} (a b : Nat) → KType {Γ} a b ≡ KP.Types.KType model {Γ} a b
    K-agrees {Γ} a b i = Shape.KType
      (λ {δ} {r} T → Atom.weak-agrees {δ} {r} T i)
      (λ {δ} r → Atom.varEl-agrees {δ} r i) {Γ} a b
    P-agrees : {Γ : M.Con} (a b : Nat) → PType {Γ} a b ≡ KP.Types.PType model {Γ} a b
    P-agrees {Γ} a b i = Shape.PType
      (λ {δ} {r} T → Atom.weak-agrees {δ} {r} T i)
      (λ {δ} r → Atom.varEl-agrees {δ} r i) {Γ} a b
