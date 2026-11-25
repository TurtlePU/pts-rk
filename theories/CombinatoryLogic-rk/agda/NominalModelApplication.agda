{-# OPTIONS --cubical --safe --guardedness #-}
module NominalModelApplication where
open import PTSPrelude
open import NominalStructure
open import NominalModel using (Model)
import NominalOperations as N
import NativeTyping as Native
import BoundedReduction as R
import NormalizedNaturalModel as NM
import NormalizedInference as I
import NormalizedFamilies as F
open import NativeInversion using (beta-path)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import Cubical.HITs.PropositionalTruncation as PT

record Application (m : Model) : Set where
  open Structure m
  field
    apply : {Γ : Con} {a b : Nat} (D : Ty Γ a) (E : Ty (ext Γ D) b) (f x : Tm Γ)
      → tyOf f ≡ (max (suc a) b , Pi D E) → tyOf x ≡ (a , subTy D id) → Tm Γ
    apply-type : {Γ : Con} {a b : Nat} (D : Ty Γ a) (E : Ty (ext Γ D) b) (f x : Tm Γ)
      (pf : tyOf f ≡ (max (suc a) b , Pi D E)) (px : tyOf x ≡ (a , subTy D id))
      → tyOf (apply D E f x pf px) ≡ (b , subTy E (single D x px))
    apply-sound : {Γ : Con} {a b : Nat} (D : Ty Γ a) (E : Ty (ext Γ D) b) (f x : Tm Γ)
      (pf : tyOf f ≡ (max (suc a) b , Pi D E)) (px : tyOf x ≡ (a , subTy D id))
      → ∥ Native.Beta (R.app (body f) (body x)) (body (apply D E f x pf px)) ∥₁

module Laws (m : Model) (op : Application m) where
  open Structure m
  open Application op public
  universe-type : {Γ : Con} {a : Nat} (D : Ty Γ a) (r : Nat) (f x : Tm Γ)
    (pf : tyOf f ≡ (suc a , Pi D (universe r))) (px : tyOf x ≡ (a , subTy D id))
    → tyOf (apply D (universe r) f x pf px) ≡ (zero , universe r)
  universe-type D r f x pf px = apply-type D (universe r) f x pf px
    ∙ cong (λ T → zero , T) (U-sub (single D x px) r)
  app-code : {Γ : Con} {a b : Nat} (D : Ty Γ a) (E : Ty (ext Γ D) b) (f x : Tm Γ)
    (pf : tyOf f ≡ (max (suc a) b , Pi D E)) (px : tyOf x ≡ (a , subTy D id))
    (V W : R.Raw Nat (NM.length (N.rawCon Γ)))
    → body f ≡ V → body x ≡ W → R.Normal (R.app V W)
    → body (apply D E f x pf px) ≡ R.app V W
  app-code D E f x pf px V W ef ex normal = F.normal-equal
    {t = body (apply D E f x pf px)} {u = R.app V W}
    (I.body-normal (N.rawTm (apply D E f x pf px))) normal
    (PT.map (λ p → Native.beta-trans (Native.beta-sym p) (beta-path (cong₂ R.app ef ex)))
      (apply-sound D E f x pf px))
