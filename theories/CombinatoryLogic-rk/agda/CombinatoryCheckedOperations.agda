{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedOperations where

-- The principal constructors share the checked direct operations. Their
-- carriers retain only data and irrelevant success, not derivation histories.
open import PTSPrelude
open import CombinatoryCheckedNormal
import CombinatoryNormalContexts as Old
import CombinatoryNormalContextOperations as K
import CombinatoryNormalAlgebra as N
import CombinatoryMetadataWitnesses as Witness
import NativeInversion as Inversion
private variable n a b r : Nat

empty : Con zero
empty = from-context Old.empty-context

extension : (Γ : Con n) → Ty Γ r → Con (suc n)
extension Γ A = from-context (Old.extension (backend-context Γ) (backend-type A))

universe : (Γ : Con n) → Nat → Ty Γ zero
universe Γ i = from-type {Γ = Γ} (K.universe (backend-context Γ) i)

product : (Γ : Con n) (A : Ty Γ a) → Ty (extension Γ A) b → Ty Γ (max (suc a) b)
product Γ A B = from-type {Γ = Γ} (K.product (backend-context Γ) (backend-type A) (backend-type B))

private
  to-term-at : {Γ : Con n} {B : Ty Γ r} (A : N.Type (native Γ) (scope Γ) r)
    → Ty.code B ≡ N.Type.code A → Tm B → N.Term A
  to-term-at {B = B} A eq t = N.convert {A = backend-type B} A
    (Inversion.beta-path (Witness.same-read (N.TypeEvidence.canonical (type-evidence B))
      (N.TypeEvidence.canonical (N.Type.evidence A)) eq)) (backend-term t)

function : (Γ : Con n) (A : Ty Γ a) {B : Ty (extension Γ A) b}
  → Tm B → Tm (product Γ A B)
function Γ A {B} t = from-term-at (product Γ A B) refl
  (K.function (backend-context Γ) (backend-type A) {B = backend-type B} (backend-term t))

weaken-type : (Γ : Con n) (D : Ty Γ a) → Ty Γ r → Ty (extension Γ D) r
weaken-type Γ D A = from-type {Γ = extension Γ D}
  (K.weaken-type (backend-context Γ) (backend-type D) (backend-type A))

weaken-term : (Γ : Con n) (D : Ty Γ a) {A : Ty Γ r} → Tm A → Tm (weaken-type Γ D A)
weaken-term Γ D {A} t = from-term-at (weaken-type Γ D A) refl
  (K.weaken-term (backend-context Γ) (backend-type D) {A = backend-type A} (backend-term t))

newest : (Γ : Con n) (A : Ty Γ a) → Tm (weaken-type Γ A A)
newest Γ A = from-term-at (weaken-type Γ A A) refl
  (K.newest (backend-context Γ) (backend-type A))

instantiate : (Γ : Con n) (A : Ty Γ a) → Ty (extension Γ A) b → Tm A → Ty Γ b
instantiate Γ A B x = from-type {Γ = Γ}
  (K.instantiate (backend-context Γ) (backend-type A) (backend-type B) (backend-term x))

application : (Γ : Con n) (A : Ty Γ a) (B : Ty (extension Γ A) b)
  → Tm (product Γ A B) → (x : Tm A) → Tm (instantiate Γ A B x)
application Γ A B f x = from-term-at (instantiate Γ A B x) refl
  (K.application (backend-context Γ) (backend-type A) (backend-type B)
    (to-term-at {B = product Γ A B} (K.product (backend-context Γ) (backend-type A) (backend-type B)) refl f)
    (backend-term x))

as-term : (Γ : Con n) (A : Ty Γ r) → Tm (universe Γ r)
as-term Γ A = from-term-at (universe Γ _) refl (K.as-term (backend-context Γ) (backend-type A))

as-type : (Γ : Con n) (r : Nat) → Tm (universe Γ r) → Ty Γ r
as-type Γ r t = from-type {Γ = Γ} (K.as-type (backend-context Γ) r
  (to-term-at {B = universe Γ r} (K.universe (backend-context Γ) r) refl t))
