{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLeibnizSymmetry where

-- Predicative symmetry lowers the predicate level. No same-level symmetry
-- or cumulativity is assumed: the input can test equality at the output level.
open import PTSPrelude
open import FiniteSyntax using (fzero)
open import NativeLeibniz
import NativeTyping as Native
import NativeSubstitution as Sub
import NativeAlgebra as Algebra
import NativeConfluence as Confluence
import BoundedReduction as Raw
private variable n a : Nat

reverse-motive : Nat → Native.Term n → Native.Term n → Native.Term n
reverse-motive k A x = Raw.lam A (equality k (Raw.shift A) (Raw.var fzero) (Raw.shift x))

symmetry : Nat → Native.Term n → Native.Term n → Native.Term n → Native.Term n
symmetry k A x e = transport-term e (reverse-motive k A x) (reflexivity k A x)

reverse-typed : {Γ : Native.Context n} {A x : Native.Term n} (k : Nat)
  → Native.Typ Γ A (Raw.U a) → Native.Typ Γ x A
  → Native.Typ Γ (reverse-motive k A x) (motive (equality-rank a k) A)
reverse-typed k hA hx = Native.abstraction hA
  (equality-sorted k (Sub.weakening hA) (Native.lookup-var fzero) (Sub.weakening hx))

reverse-beta : (k : Nat) (A x y : Native.Term n)
  → Raw.Steps (Raw.app (reverse-motive k A x) y) (equality k A y x)
reverse-beta k A x y = subst (Raw.Steps _)
  (equality-replace (Raw.single y) k (Raw.shift A) (Raw.var fzero) (Raw.shift x)
    ∙ cong₂ (λ B z → equality k B y z) (Algebra.substitute-shift A y) (Algebra.substitute-shift x y))
  (Raw.next Raw.beta Raw.done)

symmetry-typed : {Γ : Native.Context n} {A x y e : Native.Term n} (k : Nat)
  → Native.Typ Γ A (Raw.U a) → Native.Typ Γ x A → Native.Typ Γ y A
  → Native.Typ Γ e (equality (equality-rank a k) A x y)
  → Native.Typ Γ (symmetry k A x e) (equality k A y x)
symmetry-typed {A = A} {x} {y} k hA hx hy he = Native.conversion
  (transport-typed _ he (reverse-typed k hA hx)
    (Native.conversion (reflexivity-typed k hA hx)
      (arrow-apply (reverse-typed k hA hx) hx)
      (Native.beta-sym (Confluence.steps-beta (reverse-beta k A x x)))))
  (equality-sorted k hA hy hx) (Confluence.steps-beta (reverse-beta k A x y))

symmetry-reflexivity : (a k : Nat) (A x : Native.Term n)
  → Raw.Steps (symmetry k A x (reflexivity (equality-rank a k) A x)) (reflexivity k A x)
symmetry-reflexivity a k A x = transport-reflexivity (equality-rank a k) A x
  (reverse-motive k A x) (reflexivity k A x)
