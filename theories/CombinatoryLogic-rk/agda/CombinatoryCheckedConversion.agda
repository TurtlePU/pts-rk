{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedConversion where

-- Original conversion changes the type index and its success certificate;
-- the subject program is retained literally.
open import PTSPrelude
open import CombinatoryCheckedNormal
import CombinatoryNormalAlgebra as N
import NativeTyping as Native
private variable n r s : Nat

read-type : {Γ : Con n} → Ty Γ r → Native.Term n
read-type A = N.read-type (backend-type A)

read-term : {Γ : Con n} {A : Ty Γ r} → Tm A → Native.Term n
read-term t = N.read-term (backend-term t)

convert : {Γ : Con n} {A : Ty Γ r} (B : Ty Γ s)
  → Native.Beta (read-type A) (read-type B) → Tm A → Tm B
convert {Γ = Γ} {A = A} B eq t = from-term {Γ = Γ} {A = B}
  (N.convert {A = backend-type A} (backend-type B) eq (backend-term t))

convert-code : {Γ : Con n} {A : Ty Γ r} (B : Ty Γ s)
  (eq : Native.Beta (read-type A) (read-type B)) (t : Tm A)
  → Tm.code (convert {A = A} B eq t) ≡ Tm.code t
convert-code B eq t = refl
