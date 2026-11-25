{-# OPTIONS --cubical --safe --guardedness #-}
module NativeTotalApplication where
open import PTSPrelude
open import NominalTotalApplication using (TotalApplication)
import NominalTotalApplication as Total
import NominalModelApplication as Guarded
import NativeNominalModel as Model
import RawNaturalModelNative as RawModel
import LiftNaturalModel
import NativeNominalApplication as Old
import NominalOperations as N
import NominalStructure
import NormalizedTotalApplication as Raw
import NativeTyping as T
import BoundedReduction as R
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)

open NominalStructure.Structure Model.native
private module Lift = LiftNaturalModel.Lift RawModel.native

apply : {Γ : Con} → Tm Γ → Tm Γ → Tm Γ
apply {Γ} f x = N.tm (Raw.apply {N.rawCon Γ} (N.rawTm f) (N.rawTm x))

abstract
  agrees : {Γ : Con} {a b : Nat} (D : Ty Γ a) (E : Ty (ext Γ D) b) (f x : Tm Γ)
    (pf : tyOf f ≡ (max (suc a) b , Pi D E)) (px : tyOf x ≡ (a , subTy D id))
    → apply f x ≡ Old.apply-native D E f x pf px
  agrees {Γ} {a} {b} D E f x pf px = cong (N.tm {Γ})
    (Raw.guarded-agrees {N.rawCon Γ} {a} {b}
      (N.rawTy D) (N.rawTy E) (N.rawTm f) (N.rawTm x)
      (Lift.guard {Γ} {max (suc a) b} {Pi D E} {f} pf)
      (Lift.guard {Γ} {a} {subTy D id} {x} px))

  apply-type : {Γ : Con} {a b : Nat} (D : Ty Γ a) (E : Ty (ext Γ D) b) (f x : Tm Γ)
    (pf : tyOf f ≡ (max (suc a) b , Pi D E)) (px : tyOf x ≡ (a , subTy D id))
    → tyOf (apply f x) ≡ (b , subTy E (single D x px))
  apply-type {Γ} {a} {b} D E f x pf px = cong (tyOf {Γ}) (agrees D E f x pf px)
    ∙ Old.type-native {Γ} {a} {b} D E f x pf px

  apply-sound : {Γ : Con} {a b : Nat} (D : Ty Γ a) (E : Ty (ext Γ D) b) (f x : Tm Γ)
    (pf : tyOf f ≡ (max (suc a) b , Pi D E)) (px : tyOf x ≡ (a , subTy D id))
    → ∥ T.Beta (R.app (NominalStructure.body f) (NominalStructure.body x))
        (NominalStructure.body (apply f x)) ∥₁
  apply-sound {Γ} {a} {b} D E f x pf px = subst
    (λ t → ∥ T.Beta (R.app (NominalStructure.body f) (NominalStructure.body x)) t ∥₁)
    (sym (cong NominalStructure.body (agrees D E f x pf px)))
    (Old.sound-native {Γ} {a} {b} D E f x pf px)

native : TotalApplication Model.native
native = record { apply = apply ; apply-type = apply-type ; apply-sound = apply-sound }

guarded : Guarded.Application Model.native
guarded = Total.asApplication native
