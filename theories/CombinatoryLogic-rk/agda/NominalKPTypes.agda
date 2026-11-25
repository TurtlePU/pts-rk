{-# OPTIONS --cubical --safe --guardedness #-}
module NominalKPTypes where
open import PTSPrelude
open import NominalModel using (Model)
open import NominalModelCodes using (CodeLaws)
import NominalModelCodes as Codes
import NominalStructure
import NominalOperations as N
import NormalizedModelAtoms as Atoms
import NormalizedFamilies as F
import NormalizedNaturalModel as Native
import NativeCombinators as Raw
import BoundedReduction as R

module Types (m : Model) where
  open NominalStructure.Structure m
  module KTemplate (Γ : Con) (a b : Nat) where
    A₁ : Ty (ext (ext Γ (universe a)) (universe b)) a
    A₁ = subTy (varEl a) (wk (universe b))
    B₂ : Ty (ext _ A₁) b
    B₂ = subTy (varEl b) (wk A₁)
    result : Ty (ext _ B₂) a
    result = subTy (subTy A₁ (wk A₁)) (wk B₂)
    type : Ty Γ (Raw.kRank a b)
    type = Pi (universe a) (Pi (universe b) (Pi A₁ (Pi B₂ result)))
  KType : {Γ : Con} (a b : Nat) → Ty Γ (Raw.kRank a b)
  KType {Γ} = KTemplate.type Γ
  PType : {Γ : Con} (a b : Nat) → Ty Γ (suc (suc a))
  PType a b = Pi (universe a) (Pi (Pi (varEl a) (universe b)) (universe (max (suc a) b)))

module Comparison (m : Model) (laws : CodeLaws m) where
  open NominalStructure.Structure m
  open NominalStructure using (code)
  open Codes.Laws m laws
  open Types m
  module KProof (Γ : Con) (a b : Nat) where
    open KTemplate Γ a b
    abstract
      A-code : code A₁ ≡ R.var (R.fsuc R.fzero)
      A-code = weaken-code (varEl a) (universe b) ∙ cong R.shift (varEl-code a)
      B-code : code B₂ ≡ R.var (R.fsuc R.fzero)
      B-code = weaken-code (varEl b) A₁ ∙ cong R.shift (varEl-code b)
      result-code : code result ≡ R.var (R.fsuc (R.fsuc (R.fsuc R.fzero)))
      result-code = weaken-code (subTy A₁ (wk A₁)) B₂
        ∙ cong R.shift (weaken-code A₁ A₁ ∙ cong R.shift A-code)
      type-code : code type ≡ Raw.KType a b
      type-code = Pi-code (universe a) _ ∙ cong₂ R.pi (universe-code a)
        (Pi-code (universe b) _ ∙ cong₂ R.pi (universe-code b)
          (Pi-code A₁ _ ∙ cong₂ R.pi A-code
            (Pi-code B₂ result ∙ cong₂ R.pi B-code result-code)))
  abstract
    K-code : {Γ : Con} (a b : Nat) → code (KType {Γ} a b) ≡ Raw.KType a b
    K-code {Γ} = KProof.type-code Γ
    P-code : {Γ : Con} (a b : Nat) → code (PType {Γ} a b) ≡ Raw.PType a b
    P-code a b = Pi-code (universe a) _ ∙ cong₂ R.pi (universe-code a)
      (Pi-code (Pi (varEl a) (universe b)) _ ∙ cong₂ R.pi
        (Pi-code (varEl a) _ ∙ cong₂ R.pi (varEl-code a) (universe-code b))
        (universe-code (max (suc a) b)))
    K-agrees : {Γ : Con} (a b : Nat) → KType {Γ} a b ≡ N.ty (Atoms.KType (N.rawCon Γ) a b)
    K-agrees {Γ} a b = cong (N.ty {Γ} {Raw.kRank a b})
      (F.nf-path {Γ = Native.context (N.rawCon Γ)}
        {t = N.rawTy (KType {Γ} a b)} {u = Atoms.KType (N.rawCon Γ) a b} (K-code a b))
    P-agrees : {Γ : Con} (a b : Nat) → PType {Γ} a b ≡ N.ty (Atoms.PType (N.rawCon Γ) a b)
    P-agrees {Γ} a b = cong (N.ty {Γ} {suc (suc a)})
      (F.nf-path {Γ = Native.context (N.rawCon Γ)}
        {t = N.rawTy (PType {Γ} a b)} {u = Atoms.PType (N.rawCon Γ) a b} (P-code a b))
