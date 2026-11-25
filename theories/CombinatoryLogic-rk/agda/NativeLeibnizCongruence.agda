{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLeibnizCongruence where

-- Congruence for an originally typed nondependent function. Predicate
-- precomposition keeps the Leibniz level k unchanged; no equality reflection.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc; Fin)
open import NativeLeibniz
import NativeTyping as Native
import NativeSubstitution as Sub
import NativeAlgebra as Algebra
import NativeConfluence as Confluence
import BoundedReduction as Raw
private variable n m a b : Nat

precompose : Native.Term n → Native.Term n → Native.Term n → Native.Term n
precompose A f P = Raw.lam A (Raw.app (Raw.shift P) (Raw.app (Raw.shift f) (Raw.var fzero)))

precompose-typed : {Γ : Native.Context n} {A B f P : Native.Term n} (k : Nat)
  → Native.Typ Γ A (Raw.U a) → Native.Typ Γ f (arrow A B)
  → Native.Typ Γ P (motive k B) → Native.Typ Γ (precompose A f P) (motive k A)
precompose-typed k hA hf hP = Native.abstraction hA
  (arrow-apply (weaken-arrow hP) (arrow-apply (weaken-arrow hf) (Native.lookup-var fzero)))

precompose-beta : (A f P x : Native.Term n)
  → Raw.Steps (Raw.app (precompose A f P) x) (Raw.app P (Raw.app f x))
precompose-beta A f P x = subst (Raw.Steps _)
  (cong₂ Raw.app (Algebra.substitute-shift P x)
    (cong (λ g → Raw.app g x) (Algebra.substitute-shift f x)))
  (Raw.next Raw.beta Raw.done)

arrow-beta : {A B A′ B′ : Native.Term n} → Native.Beta A A′ → Native.Beta B B′
  → Native.Beta (arrow A B) (arrow A′ B′)
arrow-beta p q = Algebra.beta-pi p (Algebra.beta-rename fsuc q)

congruence : Nat → Native.Term n → Native.Term n → Native.Term n → Native.Term n → Native.Term n
congruence k A B f e = Raw.lam (motive k B)
  (Raw.app (Raw.shift e) (precompose (Raw.shift A) (Raw.shift f) (Raw.var fzero)))

congruence-typed : {Γ : Native.Context n} {A B f x y e : Native.Term n} (k : Nat)
  → Native.Typ Γ A (Raw.U a) → Native.Typ Γ B (Raw.U b)
  → Native.Typ Γ f (arrow A B) → Native.Typ Γ x A → Native.Typ Γ y A
  → Native.Typ Γ e (equality k A x y)
  → Native.Typ Γ (congruence k A B f e) (equality k B (Raw.app f x) (Raw.app f y))
congruence-typed {Γ = Γ} {A} {B} {f} {x} {y} {e} k hA hB hf hx hy he =
  Native.abstraction (motive-sorted k hB)
    (Native.conversion (specialize k he′ (precompose-typed k (Sub.weakening hA)
      (weaken-arrow hf) (Native.lookup-var fzero)))
      (arrow-sorted (fresh-typed k (arrow-apply hf hx)) (fresh-typed k (arrow-apply hf hy)))
      (arrow-beta (Confluence.steps-beta (precompose-beta (Raw.shift A) (Raw.shift f) (Raw.var fzero) (Raw.shift x)))
        (Confluence.steps-beta (precompose-beta (Raw.shift A) (Raw.shift f) (Raw.var fzero) (Raw.shift y)))))
  where
  ΓP = Native.extend Γ (motive k B)
  he′ : Native.Typ ΓP (Raw.shift e) (equality k (Raw.shift A) (Raw.shift x) (Raw.shift y))
  he′ = subst (Native.Typ ΓP (Raw.shift e)) (equality-rename fsuc k A x y) (Sub.weakening he)

reflexivity-rename : (ρ : Fin m → Fin n) (k : Nat) (A x : Native.Term m)
  → Raw.rename ρ (reflexivity k A x) ≡ reflexivity k (Raw.rename ρ A) (Raw.rename ρ x)
reflexivity-rename ρ k A x = cong (Raw.lam (motive k (Raw.rename ρ A)))
  (cong (λ z → Raw.lam (Raw.app (Raw.var fzero) z) (Raw.var fzero)) (Algebra.rename-shift ρ x))

reflexivity-specialize : (k : Nat) (A x P : Native.Term n)
  → Raw.Steps (Raw.app (reflexivity k A x) P) (Raw.lam (Raw.app P x) (Raw.var fzero))
reflexivity-specialize k A x P = subst (Raw.Steps _)
  (cong (λ z → Raw.lam (Raw.app P z) (Raw.var fzero)) (Algebra.substitute-shift x P))
  (Raw.next Raw.beta Raw.done)

congruence-reflexivity : (k : Nat) (A B f x : Native.Term n)
  → Raw.Steps (congruence k A B f (reflexivity k A x)) (reflexivity k B (Raw.app f x))
congruence-reflexivity k A B f x = subst
  (λ t → Raw.Steps t (reflexivity k B (Raw.app f x))) (sym start)
  (Raw.steps-lam Raw.done (Raw.steps-trans
    (reflexivity-specialize k (Raw.shift A) (Raw.shift x) Q)
    (Raw.steps-lam (precompose-beta (Raw.shift A) (Raw.shift f) (Raw.var fzero) (Raw.shift x)) Raw.done)))
  where
  Q = precompose (Raw.shift A) (Raw.shift f) (Raw.var fzero)
  start = cong (λ e → Raw.lam (motive k B) (Raw.app e Q)) (reflexivity-rename fsuc k A x)
