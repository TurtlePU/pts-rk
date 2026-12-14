{-# OPTIONS --cubical --safe --guardedness #-}
module NativeNominalApplication where
open import PTSPrelude
open import NominalModelApplication using (Application)
import NativeNominalModel as Native
import RawNaturalModelNative as Raw
import LiftNaturalModel
import NominalStructure
import NominalOperations as N
import NormalizedModelApplication as A
import NormalizedModelCoherence as Coherence
import NativeTyping as T
import BoundedReduction as R
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)

open NominalStructure.Structure Native.native
private module Lift = LiftNaturalModel.Lift Raw.native

apply-native : {Γ : Con} {a b : Nat} (D : Ty Γ a) (E : Ty (ext Γ D) b) (f x : Tm Γ)
  → tyOf f ≡ (max (suc a) b , Pi D E) → tyOf x ≡ (a , subTy D id) → Tm Γ
apply-native {Γ} {a} {b} D E f x pf px = N.tm
  (A.app-guarded {N.rawCon Γ} {a} {b} (N.rawTy D) (N.rawTy E) (N.rawTm f) (N.rawTm x)
    (Lift.guard {Γ} {max (suc a) b} {Pi D E} {f} pf)
    (Lift.guard {Γ} {a} {subTy D id} {x} px))

abstract
  type-native : {Γ : Con} {a b : Nat} (D : Ty Γ a) (E : Ty (ext Γ D) b) (f x : Tm Γ)
    (pf : tyOf f ≡ (max (suc a) b , Pi D E)) (px : tyOf x ≡ (a , subTy D id))
    → tyOf (apply-native D E f x pf px) ≡ (b , subTy E (single D x px))
  type-native {Γ} {a} {b} D E f x pf px = cong (N.wrapRanked {Γ})
    (A.app-guarded-type {N.rawCon Γ} {a} {b} (N.rawTy D) (N.rawTy E) (N.rawTm f) (N.rawTm x)
      (Lift.guard {Γ} {max (suc a) b} {Pi D E} {f} pf)
      (Lift.guard {Γ} {a} {subTy D id} {x} px))
  sound-native : {Γ : Con} {a b : Nat} (D : Ty Γ a) (E : Ty (ext Γ D) b) (f x : Tm Γ)
    (pf : tyOf f ≡ (max (suc a) b , Pi D E)) (px : tyOf x ≡ (a , subTy D id))
    → ∥ T.Beta (R.app (NominalStructure.body f) (NominalStructure.body x))
      (NominalStructure.body (apply-native D E f x pf px)) ∥₁
  sound-native {Γ} {a} {b} D E f x pf px = Coherence.runAp-sound {N.rawCon Γ}
    (Coherence.from-primitive-guards {N.rawCon Γ} {a} {b} (N.rawTy D) (N.rawTy E) (N.rawTm f) (N.rawTm x)
      (Lift.guard {Γ} {max (suc a) b} {Pi D E} {f} pf)
      (Lift.guard {Γ} {a} {subTy D id} {x} px))

native : Application Native.native
native = record { apply = apply-native ; apply-type = type-native ; apply-sound = sound-native }
