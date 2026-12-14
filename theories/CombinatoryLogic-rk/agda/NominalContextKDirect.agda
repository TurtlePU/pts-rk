{-# OPTIONS --cubical --safe --guardedness #-}
module NominalContextKDirect where
open import PTSPrelude
import NominalModel as Interface
import NominalTotalDecoder as Decoder
import NominalContextAtomRecipes as AtomRecipes
import NominalContextKPRecipes as KPRecipes
import NativeCombinators as Raw

module Recipes (model : Interface.Model) (decoder : Decoder.TotalDecoder model) where
  module M = Interface.Model model
  module A = AtomRecipes.Recipes model decoder
  module Type (Γ : M.Con) (a b : Nat) where
    Ua : M.Ty Γ zero
    Ua = M.universe {Γ} a
    ΓA = M.ext Γ Ua
    Ub : M.Ty ΓA zero
    Ub = M.universe {ΓA} b
    ΓAB = M.ext ΓA Ub
    D : M.Ty ΓAB a
    D = M.subTy {ΓAB} {ΓA} {a} (A.varEl {Γ} a) (A.weak {ΓA} {zero} Ub)
    Γx = M.ext ΓAB D
    wd : M.Sub Γx ΓAB
    wd = A.weak {ΓAB} {a} D
    E : M.Ty Γx b
    E = M.subTy {Γx} {ΓAB} {b} (A.varEl {ΓA} b) wd
    Γy = M.ext Γx E
    result : M.Ty Γy a
    result = M.subTy {Γy} {Γx} {a}
      (M.subTy {Γx} {ΓAB} {a} D wd) (A.weak {Γx} {b} E)
    value : M.Ty Γ (Raw.kRank a b)
    value = M.Pi {Γ} {zero} {max 1 (max (suc a) (max (suc b) a))} Ua
      (M.Pi {ΓA} {zero} {max (suc a) (max (suc b) a)} Ub
        (M.Pi {ΓAB} {a} {max (suc b) a} D (M.Pi {Γx} {b} {a} E result)))

  KType : {Γ : M.Con} (a b : Nat) → M.Ty Γ (Raw.kRank a b)
  KType {Γ} = Type.value Γ
  agrees : {Γ : M.Con} (a b : Nat) → KType {Γ} a b ≡ KPRecipes.Recipes.KType model decoder {Γ} a b
  agrees a b = refl
