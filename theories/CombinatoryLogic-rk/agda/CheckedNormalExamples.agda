{-# OPTIONS --cubical --safe --guardedness #-}
module CheckedNormalExamples where

open import PTSPrelude
open import CombinatoryCheckedNormal
import CombinatoryCheckedOperations as M
import CombinatoryCanonicalOperations as Pure
import CombinatoryAnnotatedBracket as Compiler
private variable n a b : Nat

function-code : (Γ : Con n) (A : Ty Γ a) {B : Ty (M.extension Γ A) b} (t : Tm B)
  → Tm.code (M.function Γ A {B} t) ≡ Compiler.compile-fixed (scope Γ) a (Ty.code A) (Tm.code t)
function-code Γ A t = refl

application-code : (Γ : Con n) (A : Ty Γ a) (B : Ty (M.extension Γ A) b)
  (f : Tm (M.product Γ A B)) (x : Tm A)
  → Tm.code (M.application Γ A B f x)
    ≡ Pure.apply (scope Γ) a b (Ty.code A) (Ty.code B) (Tm.code f) (Tm.code x)
application-code Γ A B f x = refl

private
  Γ = M.empty
  A : Ty Γ zero
  A = M.universe Γ zero
  B : Ty (M.extension Γ A) zero
  B = M.weaken-type Γ A A
  identity : Tm (M.product Γ A B)
  identity = M.function Γ A {B} (M.newest Γ A)
  x : Tm A
  x = M.as-term Γ (M.universe Γ 3)

whole-application-refl : M.application Γ A B identity x ≡ x
whole-application-refl = refl

whole-type-refl : M.instantiate Γ A B x ≡ A
whole-type-refl = refl

whole-context-refl : M.extension Γ (M.instantiate Γ A B x) ≡ M.extension Γ A
whole-context-refl = refl
