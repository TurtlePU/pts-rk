{-# OPTIONS --cubical --safe --guardedness #-}
module NativeCatalogueAtoms where

-- Native realizations of the minimal retained source extension. All four
-- families expand into the unchanged annotated PTS; their beta laws below
-- are raw forward reductions, stronger than the guarded source equations.
open import PTSPrelude
open import FiniteSyntax
open import BoundedReduction
open import NativeTyping
import NativeIdentityCatalogue as I
import NativeCombinators as C
import CatalogueBasis as Basis

private
  variable n : Nat

I1 : Nat → Term n
I1 a = I.subject (I.I1 a)
I6 I7 : Nat → Nat → Term n
I6 a b = I.subject (I.I6 a b)
I7 a b = I.subject (I.I7 a b)

P3 : Nat → Nat → Nat → Term n
P3 a b c = lam (U a) (pi (pi (var fzero) (U b)) (U c))

P3Type : Nat → Term n
P3Type a = pi (U a) (U (suc (suc a)))

I1-typed : (Γ : Context n) (a : Nat) → Typ Γ (I1 a) (I.declared-type (I.I1 a))
I1-typed Γ a = I.scheme-typed Γ (I.I1 a)

I6-typed : (Γ : Context n) (a b : Nat) → Typ Γ (I6 a b) (I.declared-type (I.I6 a b))
I6-typed Γ a b = I.scheme-typed Γ (I.I6 a b)

I7-typed : (Γ : Context n) (a b : Nat) → Typ Γ (I7 a b) (I.declared-type (I.I7 a b))
I7-typed Γ a b = I.scheme-typed Γ (I.I7 a b)

I1-sorted : (Γ : Context n) (a : Nat)
  → Typ Γ (I.declared-type (I.I1 a)) (U (max 1 (max (suc a) a)))
I1-sorted Γ a = product (universe a)
  (product (lookup-var fzero) (lookup-var (fsuc fzero)))

I6-sorted : (Γ : Context n) (a b : Nat)
  → Typ Γ (I.declared-type (I.I6 a b)) (U 1)
I6-sorted Γ a b = I.scheme-sorted Γ (I.I6 a b)

I7-sorted : (Γ : Context n) (a b : Nat)
  → Typ Γ (I.declared-type (I.I7 a b)) (U (suc a))
I7-sorted Γ a b = I.scheme-sorted Γ (I.I7 a b)

P3-typed : (Γ : Context n) (a b c : Nat) → Typ Γ (P3 a b c) (P3Type a)
P3-typed Γ a b c = abstraction (universe a)
  (product (product (lookup-var fzero) (universe b)) (universe c))

P3-sorted : (Γ : Context n) (a : Nat) → Typ Γ (P3Type a) (U 1)
P3-sorted Γ a = product (universe a) (universe (suc (suc a)))

I1-beta : (a : Nat) (A x : Term n)
  → Steps (app (app (I1 a) A) x) x
I1-beta a A x = next (app-left beta) (next beta done)

I6-beta : (a b : Nat) (A : Term n)
  → Steps (app (I6 a b) A) (pi A (U b))
I6-beta = I.I6-beta

I7-beta : (a b : Nat) (A x : Term n)
  → Steps (app (app (I7 a b) A) x) (U b)
I7-beta = I.I7-beta

P3-beta : (a b c : Nat) (A : Term n)
  → Steps (app (P3 a b c) A) (pi (pi A (U b)) (U c))
P3-beta a b c A = next beta done

P3-rename : ∀ {m n} (ρ : Fin m → Fin n) (a b c : Nat)
  → P3 a b c ≡ rename ρ (P3 a b c)
P3-rename ρ a b c = refl

-- Every classifier atom expands LITERALLY to a fixed original declared
-- type. Its sortedness is independently derived by original typing rules.
classifier : Basis.Atom → Term n
classifier (Basis.K a b) = C.KType a b
classifier (Basis.P a b) = C.PType a b
classifier (Basis.S a b c) = C.SType a b c
classifier (Basis.I1 a) = I.declared-type (I.I1 a)
classifier (Basis.I6 a b) = I.declared-type (I.I6 a b)
classifier (Basis.I7 a b) = I.declared-type (I.I7 a b)
classifier (Basis.P3 a b c) = P3Type a

classifier-typed : (Γ : Context n) (h : Basis.Atom)
  → Typ Γ (classifier h) (U (Basis.rank h))
classifier-typed Γ (Basis.K a b) = C.K-sorted Γ a b
classifier-typed Γ (Basis.P a b) = C.P-sorted Γ a b
classifier-typed Γ (Basis.S a b c) = C.S-sorted Γ a b c
classifier-typed Γ (Basis.I1 a) = I1-sorted Γ a
classifier-typed Γ (Basis.I6 a b) = I6-sorted Γ a b
classifier-typed Γ (Basis.I7 a b) = I7-sorted Γ a b
classifier-typed Γ (Basis.P3 a b c) = P3-sorted Γ a

classifier-rename : ∀ {m n} (ρ : Fin m → Fin n) (h : Basis.Atom)
  → classifier h ≡ rename ρ (classifier h)
classifier-rename ρ (Basis.K a b) = refl
classifier-rename ρ (Basis.P a b) = refl
classifier-rename ρ (Basis.S a b c) = refl
classifier-rename ρ (Basis.I1 a) = refl
classifier-rename ρ (Basis.I6 a b) = refl
classifier-rename ρ (Basis.I7 a b) = refl
classifier-rename ρ (Basis.P3 a b c) = refl

classifier-replace : ∀ {m n} (σ : Fin m → Term n) (h : Basis.Atom)
  → classifier h ≡ replace σ (classifier h)
classifier-replace σ (Basis.K a b) = refl
classifier-replace σ (Basis.P a b) = refl
classifier-replace σ (Basis.S a b c) = refl
classifier-replace σ (Basis.I1 a) = refl
classifier-replace σ (Basis.I6 a b) = refl
classifier-replace σ (Basis.I7 a b) = refl
classifier-replace σ (Basis.P3 a b c) = refl
