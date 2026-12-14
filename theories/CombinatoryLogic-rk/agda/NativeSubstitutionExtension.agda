{-# OPTIONS --cubical --safe --guardedness #-}
module NativeSubstitutionExtension where

-- Assemble an original typed substitution one declaration at a time.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as A
import BoundedReduction as R
private variable m n : Nat

cons : (Fin m → N.Term n) → N.Term n → Fin (suc m) → N.Term n
cons σ t i = R.caseFin i t σ

replace-cons-shift : (σ : Fin m → N.Term n) (t : N.Term n) (B : N.Term m)
  → R.replace (cons σ t) (R.shift B) ≡ R.replace σ B
replace-cons-shift σ t B = A.replace-rename fsuc (cons σ t) B

empty : {Δ : N.Context n} → Sub.TypedSub N.empty Δ (λ ())
empty ()

typed-cons : {Γ : N.Context m} {Δ : N.Context n} {σ : Fin m → N.Term n} {D : N.Term m} {t : N.Term n}
  → Sub.TypedSub Γ Δ σ → N.Typ Δ t (R.replace σ D)
  → Sub.TypedSub (N.extend Γ D) Δ (cons σ t)
typed-cons {Γ = Γ} {Δ} {σ} {D} {t} h ht i = A.fin-cases
  (λ i → N.Typ Δ (cons σ t i) (R.replace (cons σ t) (N.lookup (N.extend Γ D) i))) i
  (subst (N.Typ Δ t) (sym (replace-cons-shift σ t D)) ht)
  (λ j → subst (N.Typ Δ (σ j)) (sym (replace-cons-shift σ t (N.lookup Γ j))) (h j))

fit : {Γ : N.Context m} {Δ : N.Context n} {σ : Fin m → N.Term n} {D : N.Term m} {t T : N.Term n} {r : Nat}
  → Sub.TypedSub Γ Δ σ → N.Typ Γ D (R.U r)
  → N.Typ Δ t T → N.Beta T (R.replace σ D)
  → N.Typ Δ t (R.replace σ D)
fit h hD ht e = N.conversion ht (Sub.typed-replace h hD) e

cons-convert : {Γ : N.Context m} {Δ : N.Context n} {σ : Fin m → N.Term n} {D : N.Term m} {t T : N.Term n} {r : Nat}
  → Sub.TypedSub Γ Δ σ → N.Typ Γ D (R.U r)
  → N.Typ Δ t T → N.Beta T (R.replace σ D)
  → Sub.TypedSub (N.extend Γ D) Δ (cons σ t)
cons-convert {Γ = Γ} {Δ} {σ} {D} {t} h hD ht e =
  typed-cons {Γ = Γ} {Δ} {σ} {D} {t} h (fit {Γ = Γ} {Δ} {σ} {D} {t} h hD ht e)
