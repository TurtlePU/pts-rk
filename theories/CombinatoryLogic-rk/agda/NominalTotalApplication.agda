{-# OPTIONS --cubical --safe --guardedness #-}
module NominalTotalApplication where
open import PTSPrelude
open import NominalModel using (Model)
import NominalStructure
import NominalModelApplication as Guarded
import NativeTyping as Native
import BoundedReduction as Raw
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)

-- Point data are binary. The original annotation and typing guards are
-- retained in the laws that justify every use by the source calculus.
record TotalApplication (m : Model) : Set where
  open NominalStructure.Structure m
  field
    apply : {Γ : Con} → Tm Γ → Tm Γ → Tm Γ
    apply-type : {Γ : Con} {a b : Nat} (D : Ty Γ a) (E : Ty (ext Γ D) b) (f x : Tm Γ)
      (pf : tyOf f ≡ (max (suc a) b , Pi D E)) (px : tyOf x ≡ (a , subTy D id))
      → tyOf (apply f x) ≡ (b , subTy E (single D x px))
    apply-sound : {Γ : Con} {a b : Nat} (D : Ty Γ a) (E : Ty (ext Γ D) b) (f x : Tm Γ)
      (pf : tyOf f ≡ (max (suc a) b , Pi D E)) (px : tyOf x ≡ (a , subTy D id))
      → ∥ Native.Beta (Raw.app (NominalStructure.body f) (NominalStructure.body x))
          (NominalStructure.body (apply f x)) ∥₁

asApplication : {m : Model} → TotalApplication m → Guarded.Application m
asApplication op = record
  { apply = λ D E f x pf px → TotalApplication.apply op f x
  ; apply-type = TotalApplication.apply-type op
  ; apply-sound = TotalApplication.apply-sound op
  }
