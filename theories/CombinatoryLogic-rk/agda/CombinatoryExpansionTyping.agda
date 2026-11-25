{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryExpansionTyping where

-- Independent finite proof certificates for annotated expansion shapes.
-- These shapes are proof-side data only; the computational carriers remain
-- the existing binder-free codes. No NativeTyping/checker/model is imported,
-- and no native typing, beta or normalization theorem is a rule premise.
-- The seven pure syntactic Step constructors are reused unchanged.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import BoundedReduction as R
private variable n m : Nat

Shape : Nat → Set
Shape = R.Raw Nat

data Context : Nat → Set where
  empty : Context zero
  extend : Context n → Shape n → Context (suc n)

lookup : Context n → Fin n → Shape n
lookup empty ()
lookup (extend Γ A) i = R.shift (R.caseFin i A (lookup Γ))

data Equal {n : Nat} : Shape n → Shape n → Set where
  reflexivity : ∀ {t} → Equal t t
  step : ∀ {t u} → R.Step t u → Equal t u
  symmetry : ∀ {t u} → Equal t u → Equal u t
  transitivity : ∀ {t u v} → Equal t u → Equal u v → Equal t v

data Typing (Γ : Context n) : Shape n → Shape n → Set where
  universe : (i : Nat) → Typing Γ (R.U i) (R.U zero)
  product : ∀ {A B a b} → Typing Γ A (R.U a)
    → Typing (extend Γ A) B (R.U b) → Typing Γ (R.pi A B) (R.U (max (suc a) b))
  free : (i : Fin n) → Typing Γ (R.var i) (lookup Γ i)
  function : ∀ {A t B a} → Typing Γ A (R.U a)
    → Typing (extend Γ A) t B → Typing Γ (R.lam A t) (R.pi A B)
  application : ∀ {f x A B} → Typing Γ f (R.pi A B) → Typing Γ x A
    → Typing Γ (R.app f x) (R.substitute B x)
  conversion : ∀ {t A B r} → Typing Γ t A → Typing Γ B (R.U r)
    → Equal A B → Typing Γ t B

data WellFormed : Context n → Set where
  empty : WellFormed empty
  extend : ∀ {Γ : Context n} {A r} → WellFormed Γ
    → Typing Γ A (R.U r) → WellFormed (extend Γ A)

-- A substitution is finite data rather than a host-language function.
data Images (n : Nat) : Nat → Set where
  nil : Images n zero
  cons : Shape n → Images n m → Images n (suc m)

at : Images n m → Fin m → Shape n
at nil ()
at (cons t σ) i = R.caseFin i t (at σ)

-- Every component is checked against the fully substituted declaration.
-- The finite telescope certificate retains dependent guards explicitly.
data Substitution (Γ : Context n) : {m : Nat} → Context m → Images n m → Set where
  nil : Substitution Γ empty nil
  cons : ∀ {Δ : Context m} {A : Shape m} {σ : Images n m} {t : Shape n}
    → Substitution Γ Δ σ → Typing Γ t (R.replace (at σ) A)
    → Substitution Γ (extend Δ A) (cons t σ)
