{-# OPTIONS --cubical --safe --guardedness #-}
module DependentStrongEquality where

-- Source-defined equality for the shared dependent combinator runtime.
-- Congruence beneath abstraction is restricted to actual I/K/S images.
-- No native equality or typing judgment occurs in an equality constructor.
-- Equality is sound on all codes and complete on the existing strong-image
-- carrier. Normalization into that carrier and full-source adequacy are separate.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import DependentBracketImages
import DependentCombinatoryMachine as M
import BoundedReduction as R
import NativeTyping as N
import NativeAlgebra as A
import NativeCombinators as SKP
import NativeCatalogueAtoms as C
import DependentCombinatoryReadback as Readback
open import NativeConfluence using (steps-beta)
open import NativeInversion using (beta-path)

private
  variable m n : Nat

infix 10 _≈_
data _≈_ : {n : Nat} → Code n → Code n → Set where
  eq-refl : {t : Code n} → t ≈ t
  eq-sym : {t u : Code n} → t ≈ u → u ≈ t
  eq-trans : {t u v : Code n} → t ≈ u → u ≈ v → t ≈ v
  eq-app : {f g x y : Code n} → f ≈ g → x ≈ y → f · x ≈ g · y
  beta-I : (a : Nat) (A x : Code n) → identity-atom a · A · x ≈ x
  beta-K : (a b : Nat) (A B x y : Code n) → atom (M.k a b) · A · B · x · y ≈ x
  beta-S : (a b c : Nat) (A B C f g x : Code n)
    → atom (M.s a b c) · A · B · C · f · g · x ≈ f · x · (g · x)
  beta-I7 : (a b : Nat) (A x : Code n) → i7 a b · A · x ≈ atom (M.universe b)
  xi-image : {A A′ f f′ : Code n} {b b′ : Code (suc n)}
    → Image A f b → Image A′ f′ b′ → A ≈ A′ → b ≈ b′ → f ≈ f′
  pi-image : {A A′ f f′ : Code n} {b b′ : Code (suc n)}
    → (a r a′ r′ : Nat) → Image A f b → Image A′ f′ b′
    → A ≈ A′ → b ≈ b′
    → atom (M.p a r) · A · f ≈ atom (M.p a′ r′) · A′ · f′
  beta-image : {A f : Code n} {b : Code (suc n)} (p : Image A f b) (x : Code n)
    → f · x ≈ apply-image p x
  eq-replace : {t u : Code m} (σ τ : Fin m → Code n)
    → t ≈ u → (∀ i → σ i ≈ τ i) → replace σ t ≈ replace τ u

-- Products are compared as universe TERMS, not merely after decoding.
-- Forward reduction to the exact original product justifies this rule.
product-image-sound : {A f : Code n} {b : Code (suc n)}
  → (a r : Nat) → Image A f b
  → R.Steps (expand (atom (M.p a r) · A · f)) (R.pi (expand A) (expand b))
product-image-sound {A = A} {f} {b} a r p = R.steps-trans
  (SKP.P-beta a r (expand A) (expand f))
  (R.steps-pi R.done (R.steps-trans
    (R.steps-app (Readback.rename-steps fsuc (image-sound p)) R.done)
    (subst (R.Steps _) (Readback.opening-identity (expand b)) (R.next R.beta R.done))))

sound : {t u : Code n} → t ≈ u → N.Beta (expand t) (expand u)
sound eq-refl = N.beta-refl
sound (eq-sym p) = N.beta-sym (sound p)
sound (eq-trans p q) = N.beta-trans (sound p) (sound q)
sound (eq-app p q) = A.beta-app (sound p) (sound q)
sound (beta-I a A x) = steps-beta (C.I1-beta a (expand A) (expand x))
sound (beta-K a b A B x y) = steps-beta
  (SKP.K-beta a b (expand A) (expand B) (expand x) (expand y))
sound (beta-S a b c A B C f g x) = steps-beta
  (SKP.S-beta a b c (expand A) (expand B) (expand C) (expand f) (expand g) (expand x))
sound (beta-I7 a b A x) = steps-beta (C.I7-beta a b (expand A) (expand x))
sound (xi-image p q eA eb) = N.beta-trans (steps-beta (image-sound p))
  (N.beta-trans (A.beta-lam (sound eA) (sound eb)) (N.beta-sym (steps-beta (image-sound q))))
sound (pi-image a r a′ r′ p q eA eb) =
  N.beta-trans (steps-beta (product-image-sound a r p))
    (N.beta-trans (A.beta-pi (sound eA) (sound eb))
      (N.beta-sym (steps-beta (product-image-sound a′ r′ q))))
sound (beta-image p x) = steps-beta (apply-sound p x)
sound (eq-replace {t = t} {u} σ τ p q) =
  N.beta-trans (beta-path (expand-replace σ t))
    (N.beta-trans (A.beta-replace (λ i → expand (σ i)) (sound p))
      (N.beta-trans (A.beta-replace-images (λ i → expand (σ i)) (λ i → expand (τ i))
        (λ i → sound (q i)) (expand u)) (beta-path (sym (expand-replace τ u)))))

-- The two sides are unsaturated, different combinator spines. Equality
-- follows by reducing their open bodies, without applying function eta.
abstract-K : (a r s : Nat) (A T D TF B C t : Code n)
  → atom (M.s a r s) · A · B · C
       · (atom (M.k r a) · TF · A · (atom (M.k r s) · T · D · t))
       · (identity-atom a · A)
    ≈ atom (M.k r a) · T · A · t
abstract-K a r s A T D TF B C t = xi-image
  (application a r s B C (constant r a TF (atom (M.k r s) · T · D · t)) (identity a))
  (constant r a T t) eq-refl
  (beta-K r s (rename fsuc T) (rename fsuc D) (rename fsuc t) (var fzero))

open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (tt)
open import NativeConfluence using (beta-to-normal; IsLam; par-lam-body; step-par)

private
  steps-lambda : {t u : N.Term n} → R.Steps t u → IsLam t → IsLam u
  steps-lambda R.done h = h
  steps-lambda (R.next p ps) h = steps-lambda ps (fst (par-lam-body (step-par p) h))

-- In particular, even an image whose body is a fresh application of a
-- function variable cannot be identified with that variable by eta.
image-not-variable : {A f : Code n} {b : Code (suc n)}
  → Image A f b → (i : Fin n) → f ≈ var i → ⊥
image-not-variable p i e = steps-lambda
  (beta-to-normal (N.beta-trans (N.beta-sym (steps-beta (image-sound p))) (sound e)) tt) tt

import DependentStrongImages as S
open import Cubical.Data.Empty using (rec)
open import Cubical.Data.Sigma.Base using (_×_)
open import NativeConfluence using (normal-results-coherent)

private
  -- An ordinary observation of original syntax avoids indexed matching on
  -- equality proofs. Native syntax occurs only in this adequacy argument.
  Parts : N.Term n → N.Term n → Set
  Parts (R.U i) (R.U j) = i ≡ j
  Parts (R.var i) (R.var j) = i ≡ j
  Parts (R.pi A b) (R.pi A′ b′) = (A ≡ A′) × (b ≡ b′)
  Parts (R.lam A b) (R.lam A′ b′) = (A ≡ A′) × (b ≡ b′)
  Parts (R.app f x) (R.app g y) = (f ≡ g) × (x ≡ y)
  Parts _ _ = ⊥

  parts-refl : (t : N.Term n) → Parts t t
  parts-refl (R.U i) = refl
  parts-refl (R.var i) = refl
  parts-refl (R.pi A b) = refl , refl
  parts-refl (R.lam A b) = refl , refl
  parts-refl (R.app f x) = refl , refl

  parts : {t u : N.Term n} → t ≡ u → Parts t u
  parts {t = t} e = subst (Parts t) e (parts-refl t)

  eq-path : {t u : Code n} → t ≡ u → t ≈ u
  eq-path {t = t} e = subst (t ≈_) e eq-refl

mutual
  readback-reflects : {t u : Code n} (p : S.Strong t) (q : S.Strong u)
    → S.readback p ≡ S.readback q → t ≈ u
  readback-reflects {n = n} (S.universe i) (S.universe j) e =
    eq-path (cong (λ k → atom {n = n} (M.universe k)) (parts e))
  readback-reflects (S.universe i) (S.neutral (S.free j)) e = rec (parts e)
  readback-reflects (S.universe i) (S.neutral (S.application f x)) e = rec (parts e)
  readback-reflects (S.universe i) (S.function p A b) e = rec (parts e)
  readback-reflects (S.universe i) (S.product a r p A b) e = rec (parts e)
  readback-reflects (S.neutral (S.free i)) (S.universe j) e = rec (parts e)
  readback-reflects (S.neutral (S.application f x)) (S.universe j) e = rec (parts e)
  readback-reflects (S.neutral p) (S.neutral q) e = neutral-reflects p q e
  readback-reflects (S.neutral (S.free i)) (S.function p A b) e = rec (parts e)
  readback-reflects (S.neutral (S.application f x)) (S.function p A b) e = rec (parts e)
  readback-reflects (S.neutral (S.free i)) (S.product a r p A b) e = rec (parts e)
  readback-reflects (S.neutral (S.application f x)) (S.product a r p A b) e = rec (parts e)
  readback-reflects (S.function p A b) (S.universe i) e = rec (parts e)
  readback-reflects (S.function p A b) (S.neutral (S.free i)) e = rec (parts e)
  readback-reflects (S.function p A b) (S.neutral (S.application f x)) e = rec (parts e)
  readback-reflects (S.function p A b) (S.function q A′ b′) e =
    xi-image p q (readback-reflects A A′ (fst (parts e)))
      (readback-reflects b b′ (snd (parts e)))
  readback-reflects (S.function p A b) (S.product a r q A′ b′) e = rec (parts e)
  readback-reflects (S.product a r p A b) (S.universe i) e = rec (parts e)
  readback-reflects (S.product a r p A b) (S.neutral (S.free i)) e = rec (parts e)
  readback-reflects (S.product a r p A b) (S.neutral (S.application f x)) e = rec (parts e)
  readback-reflects (S.product a r p A b) (S.function q A′ b′) e = rec (parts e)
  readback-reflects (S.product a r p A b) (S.product a′ r′ q A′ b′) e =
    pi-image a r a′ r′ p q (readback-reflects A A′ (fst (parts e)))
      (readback-reflects b b′ (snd (parts e)))

  neutral-reflects : {t u : Code n} (p : S.Neutral t) (q : S.Neutral u)
    → S.read-neutral p ≡ S.read-neutral q → t ≈ u
  neutral-reflects (S.free i) (S.free j) e = eq-path (cong var (parts e))
  neutral-reflects (S.free i) (S.application f x) e = rec (parts e)
  neutral-reflects (S.application f x) (S.free i) e = rec (parts e)
  neutral-reflects (S.application f x) (S.application g y) e =
    eq-app (neutral-reflects f g (fst (parts e))) (readback-reflects x y (snd (parts e)))

-- Completeness on the existing strong-image carrier, for arbitrary native
-- beta evidence and image metadata. This does not assert that an arbitrary
-- runtime program can be normalized or reconstructed in that carrier.
strong-complete : {t u : Code n} → S.Strong t → S.Strong u
  → N.Beta (expand t) (expand u) → t ≈ u
strong-complete p q e = readback-reflects p q
  (normal-results-coherent e (S.readback-sound p) (S.readback-sound q)
    (S.readback-normal p) (S.readback-normal q))
