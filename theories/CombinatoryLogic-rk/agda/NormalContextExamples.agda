{-# OPTIONS --cubical --safe --guardedness #-}
module NormalContextExamples where

open import PTSPrelude
import CombinatoryNormalContexts as Context
import CombinatoryNormalContextOperations as M
import CombinatoryNormalAlgebra as N
import CombinatoryCanonicalOperations as Pure
import CombinatoryAnnotatedBracket as Compiler
private variable n a b : Nat

-- Data projections contain no context conversion or certificate reconstruction.
function-code : (Γ : Context.Context n) (A : Context.Ty Γ a)
  {B : Context.Ty (Context.extension Γ A) b} (t : Context.Tm (Context.extension Γ A) B)
  → N.Term.code (M.function Γ A {B} t)
    ≡ Compiler.compile-fixed (Context.scope Γ) a (N.Type.code A) (N.Term.code t)
function-code Γ A t = refl

application-code : (Γ : Context.Context n) (A : Context.Ty Γ a)
  (B : Context.Ty (Context.extension Γ A) b)
  (f : Context.Tm Γ (M.product Γ A B)) (x : Context.Tm Γ A)
  → N.Term.code (M.application Γ A B f x)
    ≡ Pure.apply (Context.scope Γ) a b (N.Type.code A) (N.Type.code B) (N.Term.code f) (N.Term.code x)
application-code Γ A B f x = refl

private
  Γ = Context.empty-context
  A : Context.Ty Γ zero
  A = M.universe Γ zero
  B : Context.Ty (Context.extension Γ A) zero
  B = M.weaken-type Γ A A
  identity : Context.Tm Γ (M.product Γ A B)
  identity = M.function Γ A {B} (M.newest Γ A)
  x : Context.Tm Γ A
  x = M.as-term Γ (M.universe Γ 3)
  result : Context.Tm Γ (M.instantiate Γ A B x)
  result = M.application Γ A B identity x

whole-public-application-refl : result ≡ x
whole-public-application-refl = refl

whole-public-type-refl : M.instantiate Γ A B x ≡ A
whole-public-type-refl = refl
