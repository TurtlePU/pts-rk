{-# OPTIONS --cubical --safe --guardedness #-}
module NativeResultComparison where

-- Structural result observation in the documented word-operation model.
-- Tags, universe labels and de Bruijn indices are compared as machine words;
-- all matching subtrees are visited eagerly. No normalization occurs here.
open import PTSPrelude
open import Cubical.Data.Nat using (_+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty using (rec)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import NativeTyping as N
open import Cubical.Data.Nat.Properties using (discreteℕ)
open import Cubical.Data.FinData.Properties using (discreteFin)
import BoundedReduction as R
private variable n : Nat

answer : {A : Set} → Dec A → Bool
answer (yes p) = true
answer (no p) = false
accepted : {A : Set} (test : Dec A) → answer test ≡ true → A
accepted (yes p) e = p
accepted (no p) e = rec (false≢true e)
accepts : {A : Set} (test : Dec A) → A → answer test ≡ true
accepts (yes p) q = refl
accepts (no p) q = rec (p q)

private
  _∧_ : Bool → Bool → Bool
  true ∧ c = c
  false ∧ c = false

  left-true : (b c : Bool) → b ∧ c ≡ true → b ≡ true
  left-true true c e = refl
  left-true false c e = rec (false≢true e)
  right-true : (b c : Bool) → b ∧ c ≡ true → c ≡ true
  right-true true c e = e
  right-true false c e = rec (false≢true e)

equal : (t u : N.Term n) → Bool
equal (R.U i) (R.U j) = answer (discreteℕ i j)
equal (R.U i) (R.var j) = false
equal (R.U i) (R.pi C D) = false
equal (R.U i) (R.lam C d) = false
equal (R.U i) (R.app g y) = false
equal (R.var i) (R.U j) = false
equal (R.var i) (R.var j) = answer (discreteFin i j)
equal (R.var i) (R.pi C D) = false
equal (R.var i) (R.lam C d) = false
equal (R.var i) (R.app g y) = false
equal (R.pi A B) (R.U j) = false
equal (R.pi A B) (R.var j) = false
equal (R.pi A B) (R.pi C D) = equal A C ∧ equal B D
equal (R.pi A B) (R.lam C d) = false
equal (R.pi A B) (R.app g y) = false
equal (R.lam A b) (R.U j) = false
equal (R.lam A b) (R.var j) = false
equal (R.lam A b) (R.pi C D) = false
equal (R.lam A b) (R.lam C d) = equal A C ∧ equal b d
equal (R.lam A b) (R.app g y) = false
equal (R.app f x) (R.U j) = false
equal (R.app f x) (R.var j) = false
equal (R.app f x) (R.pi C D) = false
equal (R.app f x) (R.lam C d) = false
equal (R.app f x) (R.app g y) = equal f g ∧ equal x y

equal-sound : (t u : N.Term n) → equal t u ≡ true → t ≡ u
equal-sound (R.U i) (R.U j) e = cong R.U (accepted (discreteℕ i j) e)
equal-sound (R.U i) (R.var j) e = rec (false≢true e)
equal-sound (R.U i) (R.pi C D) e = rec (false≢true e)
equal-sound (R.U i) (R.lam C d) e = rec (false≢true e)
equal-sound (R.U i) (R.app g y) e = rec (false≢true e)
equal-sound (R.var i) (R.U j) e = rec (false≢true e)
equal-sound (R.var i) (R.var j) e = cong R.var (accepted (discreteFin i j) e)
equal-sound (R.var i) (R.pi C D) e = rec (false≢true e)
equal-sound (R.var i) (R.lam C d) e = rec (false≢true e)
equal-sound (R.var i) (R.app g y) e = rec (false≢true e)
equal-sound (R.pi A B) (R.U j) e = rec (false≢true e)
equal-sound (R.pi A B) (R.var j) e = rec (false≢true e)
equal-sound (R.pi A B) (R.pi C D) e = cong₂ R.pi (equal-sound A C (left-true (equal A C) (equal B D) e)) (equal-sound B D (right-true (equal A C) (equal B D) e))
equal-sound (R.pi A B) (R.lam C d) e = rec (false≢true e)
equal-sound (R.pi A B) (R.app g y) e = rec (false≢true e)
equal-sound (R.lam A b) (R.U j) e = rec (false≢true e)
equal-sound (R.lam A b) (R.var j) e = rec (false≢true e)
equal-sound (R.lam A b) (R.pi C D) e = rec (false≢true e)
equal-sound (R.lam A b) (R.lam C d) e = cong₂ R.lam (equal-sound A C (left-true (equal A C) (equal b d) e)) (equal-sound b d (right-true (equal A C) (equal b d) e))
equal-sound (R.lam A b) (R.app g y) e = rec (false≢true e)
equal-sound (R.app f x) (R.U j) e = rec (false≢true e)
equal-sound (R.app f x) (R.var j) e = rec (false≢true e)
equal-sound (R.app f x) (R.pi C D) e = rec (false≢true e)
equal-sound (R.app f x) (R.lam C d) e = rec (false≢true e)
equal-sound (R.app f x) (R.app g y) e = cong₂ R.app (equal-sound f g (left-true (equal f g) (equal x y) e)) (equal-sound x y (right-true (equal f g) (equal x y) e))

equal-self : (t : N.Term n) → equal t t ≡ true
equal-self (R.U i) = accepts (discreteℕ i i) refl
equal-self (R.var i) = accepts (discreteFin i i) refl
equal-self (R.pi A B) = cong₂ _∧_ (equal-self A) (equal-self B)
equal-self (R.lam A b) = cong₂ _∧_ (equal-self A) (equal-self b)
equal-self (R.app f x) = cong₂ _∧_ (equal-self f) (equal-self x)

equal-complete : (t u : N.Term n) → t ≡ u → equal t u ≡ true
equal-complete t u e = subst (λ v → equal t v ≡ true) e (equal-self t)

work : (t u : N.Term n) → Nat
work (R.U i) (R.U j) = 1
work (R.U i) (R.var j) = 1
work (R.U i) (R.pi C D) = 1
work (R.U i) (R.lam C d) = 1
work (R.U i) (R.app g y) = 1
work (R.var i) (R.U j) = 1
work (R.var i) (R.var j) = 1
work (R.var i) (R.pi C D) = 1
work (R.var i) (R.lam C d) = 1
work (R.var i) (R.app g y) = 1
work (R.pi A B) (R.U j) = 1
work (R.pi A B) (R.var j) = 1
work (R.pi A B) (R.pi C D) = suc (work A C + work B D)
work (R.pi A B) (R.lam C d) = 1
work (R.pi A B) (R.app g y) = 1
work (R.lam A b) (R.U j) = 1
work (R.lam A b) (R.var j) = 1
work (R.lam A b) (R.pi C D) = 1
work (R.lam A b) (R.lam C d) = suc (work A C + work b d)
work (R.lam A b) (R.app g y) = 1
work (R.app f x) (R.U j) = 1
work (R.app f x) (R.var j) = 1
work (R.app f x) (R.pi C D) = 1
work (R.app f x) (R.lam C d) = 1
work (R.app f x) (R.app g y) = suc (work f g + work x y)

work-bound : (t u : N.Term n) → work t u ≤ R.nodes t
work-bound (R.U i) (R.U j) = ≤-refl
work-bound (R.U i) (R.var j) = ≤-refl
work-bound (R.U i) (R.pi C D) = ≤-refl
work-bound (R.U i) (R.lam C d) = ≤-refl
work-bound (R.U i) (R.app g y) = ≤-refl
work-bound (R.var i) (R.U j) = ≤-refl
work-bound (R.var i) (R.var j) = ≤-refl
work-bound (R.var i) (R.pi C D) = ≤-refl
work-bound (R.var i) (R.lam C d) = ≤-refl
work-bound (R.var i) (R.app g y) = ≤-refl
work-bound (R.pi A B) (R.U j) = suc-≤-suc zero-≤
work-bound (R.pi A B) (R.var j) = suc-≤-suc zero-≤
work-bound (R.pi A B) (R.pi C D) = suc-≤-suc (≤-+-≤ (work-bound A C) (work-bound B D))
work-bound (R.pi A B) (R.lam C d) = suc-≤-suc zero-≤
work-bound (R.pi A B) (R.app g y) = suc-≤-suc zero-≤
work-bound (R.lam A b) (R.U j) = suc-≤-suc zero-≤
work-bound (R.lam A b) (R.var j) = suc-≤-suc zero-≤
work-bound (R.lam A b) (R.pi C D) = suc-≤-suc zero-≤
work-bound (R.lam A b) (R.lam C d) = suc-≤-suc (≤-+-≤ (work-bound A C) (work-bound b d))
work-bound (R.lam A b) (R.app g y) = suc-≤-suc zero-≤
work-bound (R.app f x) (R.U j) = suc-≤-suc zero-≤
work-bound (R.app f x) (R.var j) = suc-≤-suc zero-≤
work-bound (R.app f x) (R.pi C D) = suc-≤-suc zero-≤
work-bound (R.app f x) (R.lam C d) = suc-≤-suc zero-≤
work-bound (R.app f x) (R.app g y) = suc-≤-suc (≤-+-≤ (work-bound f g) (work-bound x y))
