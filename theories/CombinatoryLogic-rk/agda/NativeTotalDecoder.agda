{-# OPTIONS --cubical --safe --guardedness #-}
module NativeTotalDecoder where

open import PTSPrelude
open import NominalTotalDecoder using (TotalDecoder)
import NominalTotalDecoder as Total
import NominalModel
import NativeNominalModel as Model
import RawNaturalModelNative as RawModel
import LiftNaturalModel
import NominalOperations as N
import NominalStructure
import NormalizedTotalDecoder as Raw
import NativeTyping as T
import NormalizedNaturalModel as M
open import BoundedReduction using (U)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)

open NominalStructure.Structure Model.native
private module Lift = LiftNaturalModel.Lift RawModel.native

decode : {Γ : Con} (r : Nat) → Tm Γ → Ty Γ r
decode {Γ} r t = N.ty (Raw.decode {N.rawCon Γ} r (N.rawTm t))

abstract
  agrees : {Γ : Con} (r : Nat) (t : Tm Γ)
    (p : tyOf {Γ} t ≡ (zero , universe {Γ} r))
    → decode {Γ} r t ≡ El {Γ} r t p
  agrees {Γ} r t p = cong (N.ty {Γ} {r})
    (Raw.agrees {N.rawCon Γ} r (N.rawTm t)
      (Lift.guard {Γ} {zero} {universe {Γ} r} {t} p))

  body-agrees : {Γ : Con} (r : Nat) (t : Tm Γ)
    (p : tyOf {Γ} t ≡ (zero , universe {Γ} r))
    → NominalStructure.code (decode {Γ} r t) ≡ NominalStructure.body t
  body-agrees {Γ} r t p = Raw.body-agrees {N.rawCon Γ} r (N.rawTm t)
    (Lift.guard {Γ} {zero} {universe {Γ} r} {t} p)

decode-typed : {Γ : Con} (r : Nat) (t : Tm Γ)
  → ∥ T.Typ (M.context (N.rawCon Γ))
      (NominalStructure.code (decode {Γ} r t)) (U r) ∥₁
decode-typed {Γ} r t = Raw.decode-typed {N.rawCon Γ} r (N.rawTm t)

native : TotalDecoder Model.native
native = record { decode = decode ; agrees = agrees }

-- A native model with the same valid interpretation and definitionally
-- proof-independent decoding.  All remaining operations are unchanged.
model : NominalModel.Model
model = Total.toModel Model.native native
