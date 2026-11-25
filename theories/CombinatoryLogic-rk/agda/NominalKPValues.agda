{-# OPTIONS --cubical --safe --guardedness #-}
module NominalKPValues where
open import PTSPrelude
import NominalModel as Interface
import NominalKPTypes as KP
import NominalStructure
import NativeCombinators as Raw

record Values (model : Interface.Model) : Set where
  module M = Interface.Model model
  field
    K P : {Γ : M.Con} (a b : Nat) → M.Tm Γ
    K-type : {Γ : M.Con} (a b : Nat)
      → M.tyOf {Γ} (K {Γ} a b) ≡ (Raw.kRank a b , KP.Types.KType model {Γ} a b)
    P-type : {Γ : M.Con} (a b : Nat)
      → M.tyOf {Γ} (P {Γ} a b) ≡ (suc (suc a) , KP.Types.PType model {Γ} a b)
    K-code : {Γ : M.Con} (a b : Nat) → NominalStructure.body (K {Γ} a b) ≡ Raw.K a b
    P-code : {Γ : M.Con} (a b : Nat) → NominalStructure.body (P {Γ} a b) ≡ Raw.P a b
