{-# OPTIONS --cubical --safe --guardedness #-}
module NominalSConstructor where

open import PTSPrelude
open import NominalModel using (Model)
open import NominalModelCodes using (CodeLaws)
import NominalTotalDecoder as Decoder
import NominalTotalApplication as Application
import NominalSValues as Interface
import NominalSAtomTyping as Retype
import NominalOperations as N
import NominalStructure
import NormalizedModelAtoms as Atoms
import NativeCombinators as Raw

module Build (model : Model) (decoder : Decoder.TotalDecoder model)
  (application : Application.TotalApplication model) (codes : CodeLaws model) where
  private
    module M = Model model
    module T = Interface.Target model decoder application codes

  make : (value : {Γ : N.Con} (a b c : Nat) → N.Tm Γ)
    → ({Γ : N.Con} (a b c : Nat)
      → M.tyOf {Γ} (value {Γ} a b c)
        ≡ (Raw.sRank a b c , N.ty {Γ} {Raw.sRank a b c}
          (Atoms.SType (N.rawCon Γ) a b c)))
    → ({Γ : N.Con} (a b c : Nat)
      → NominalStructure.body (value {Γ} a b c) ≡ Raw.S a b c)
    → Interface.Values model decoder application codes
  make value typed code = record
    { S = value
    ; S-type = λ {Γ} a b c g → Retype.Template.typed
        T.adapted T.adaptedCodes T.adaptedOp Γ a b c
        (value {Γ} a b c) (typed {Γ} a b c) g
    ; S-code = code
    }

  Original : (Γ : N.Con) (a b c : Nat) → Set
  Original Γ a b c = Σ (N.Tm Γ) λ value → M.tyOf {Γ} value
    ≡ (Raw.sRank a b c , N.ty {Γ} {Raw.sRank a b c}
      (Atoms.SType (N.rawCon Γ) a b c))

  -- Keep the dependent value/typing pair intact during native specialization.
  from-pair : (original : {Γ : N.Con} (a b c : Nat) → Original Γ a b c)
    → ({Γ : N.Con} (a b c : Nat)
      → NominalStructure.body (fst (original {Γ} a b c)) ≡ Raw.S a b c)
    → Interface.Values model decoder application codes
  from-pair original code = make
    (λ {Γ} a b c → fst (original {Γ} a b c))
    (λ {Γ} a b c → snd (original {Γ} a b c)) code
