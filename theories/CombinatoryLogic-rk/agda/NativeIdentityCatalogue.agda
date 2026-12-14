{-# OPTIONS --cubical --safe --guardedness #-}
module NativeIdentityCatalogue where

-- The seven identity schemes retained by the compact Hilbert catalogue.
-- Their only parameters are ranks. Expansions and proofs use the original
-- annotated native syntax and six typing rules; no native primitive is added.
open import PTSPrelude
open import FiniteSyntax
open import BoundedReduction
open import NativeTyping
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)

private
  variable n : Nat
  v0 : Term (suc n)
  v0 = var fzero
  v1 : Term (suc (suc n))
  v1 = var (fsuc fzero)

  max-suc : (a : Nat) → max (suc a) a ≡ suc a
  max-suc zero = refl
  max-suc (suc a) = cong suc (max-suc a)

  retarget : {Γ : Context n} {t A B : Term n}
    → A ≡ B → Typ Γ t A → Typ Γ t B
  retarget p = subst (Typ _ _) p

data Scheme : Set where
  I1 I2 I3 I4 : Nat → Scheme
  I5 I6 I7 : Nat → Nat → Scheme

subject : Scheme → Term n
subject (I1 a) = lam (U a) (lam v0 v0)
subject (I2 a) = pi (U a) (pi v0 v1)
subject (I3 a) = lam (U a) (pi v0 v1)
subject (I4 a) = lam (U a) (lam v0 v1)
subject (I5 a b) = pi (U a) (pi v0 (U b))
subject (I6 a b) = lam (U a) (pi v0 (U b))
subject (I7 a b) = lam (U a) (lam v0 (U b))

declared-type : Scheme → Term n
declared-type (I1 a) = pi (U a) (pi v0 v1)
declared-type (I2 a) = U (suc a)
declared-type (I3 a) = pi (U a) (U (suc a))
declared-type (I4 a) = pi (U a) (pi v0 (U a))
declared-type (I5 a b) = U (suc a)
declared-type (I6 a b) = pi (U a) (U (suc a))
declared-type (I7 a b) = pi (U a) (pi v0 (U zero))

type-rank : Scheme → Nat
type-rank (I1 a) = suc a
type-rank (I2 a) = zero
type-rank (I3 a) = 1
type-rank (I4 a) = suc a
type-rank (I5 a b) = zero
type-rank (I6 a b) = 1
type-rank (I7 a b) = suc a

scheme-typed : (Γ : Context n) (s : Scheme) → Typ Γ (subject s) (declared-type s)
scheme-typed Γ (I1 a) = abstraction (universe a)
  (abstraction (lookup-var fzero) (lookup-var fzero))
scheme-typed Γ (I2 a) = retarget (cong (λ r → U (max 1 r)) (max-suc a))
  (product (universe a) (product (lookup-var fzero) (lookup-var (fsuc fzero))))
scheme-typed Γ (I3 a) = retarget (cong (λ r → pi (U a) (U r)) (max-suc a))
  (abstraction (universe a) (product (lookup-var fzero) (lookup-var (fsuc fzero))))
scheme-typed Γ (I4 a) = abstraction (universe a)
  (abstraction (lookup-var fzero) (lookup-var (fsuc fzero)))
scheme-typed Γ (I5 a b) = product (universe a) (product (lookup-var fzero) (universe b))
scheme-typed Γ (I6 a b) = abstraction (universe a) (product (lookup-var fzero) (universe b))
scheme-typed Γ (I7 a b) = abstraction (universe a) (abstraction (lookup-var fzero) (universe b))

scheme-sorted : (Γ : Context n) (s : Scheme)
  → Typ Γ (declared-type s) (U (type-rank s))
scheme-sorted Γ (I1 a) = scheme-typed Γ (I2 a)
scheme-sorted Γ (I2 a) = universe (suc a)
scheme-sorted Γ (I3 a) = product (universe a) (universe (suc a))
scheme-sorted Γ (I4 a) = scheme-typed Γ (I5 a a)
scheme-sorted Γ (I5 a b) = universe (suc a)
scheme-sorted Γ (I6 a b) = product (universe a) (universe (suc a))
scheme-sorted Γ (I7 a b) = scheme-typed Γ (I5 a zero)

-- Product exposure changes the first product below an initial lambda
-- prefix. It is a finite syntactic table, with no eta principle.
expose : Term n → Maybe (Term n)
expose (pi A B) = just (lam A B)
expose (lam A b) with expose b
... | just c = just (lam A c)
... | nothing = nothing
expose (U _) = nothing
expose (var _) = nothing
expose (app _ _) = nothing

exposure : Scheme → Maybe Scheme
exposure (I1 a) = nothing
exposure (I2 a) = just (I3 a)
exposure (I3 a) = just (I4 a)
exposure (I4 a) = nothing
exposure (I5 a b) = just (I6 a b)
exposure (I6 a b) = just (I7 a b)
exposure (I7 a b) = nothing

map-subject : Maybe Scheme → Maybe (Term n)
map-subject nothing = nothing
map-subject (just s) = just (subject s)

exposure-exact : (s : Scheme) → expose (subject {n} s) ≡ map-subject (exposure s)
exposure-exact (I1 a) = refl
exposure-exact (I2 a) = refl
exposure-exact (I3 a) = refl
exposure-exact (I4 a) = refl
exposure-exact (I5 a b) = refl
exposure-exact (I6 a b) = refl
exposure-exact (I7 a b) = refl

-- The concrete family which avoids the self-dependent SKP quotation call.
I6-beta : (a b : Nat) (A : Term n)
  → Steps (app (subject (I6 a b)) A) (pi A (U b))
I6-beta a b A = next beta done

I7-beta : (a b : Nat) (A x : Term n)
  → Steps (app (app (subject (I7 a b)) A) x) (U b)
I7-beta a b A x = next (app-left beta) (next beta done)

-- The only classifier outside this seven-shape subcatalogue is P5, the
-- universe arrow already represented by the finite K/P macro. This table
-- records exact native syntax, not a general type-quotation operation.
data Classifier : Set where
  sort : Nat → Classifier
  identity : Scheme → Classifier
  universe-arrow : Nat → Nat → Classifier

classifier-term : Classifier → Term n
classifier-term (sort a) = U a
classifier-term (identity s) = subject s
classifier-term (universe-arrow a b) = pi (U a) (U b)

classifier-type : Classifier → Term n
classifier-type (sort a) = U zero
classifier-type (identity s) = declared-type s
classifier-type (universe-arrow a b) = U 1

classifier-typed : (Γ : Context n) (c : Classifier)
  → Typ Γ (classifier-term c) (classifier-type c)
classifier-typed Γ (sort a) = universe a
classifier-typed Γ (identity s) = scheme-typed Γ s
classifier-typed Γ (universe-arrow a b) = product (universe a) (universe b)

type-code : Scheme → Classifier
type-code (I1 a) = identity (I2 a)
type-code (I2 a) = sort (suc a)
type-code (I3 a) = universe-arrow a (suc a)
type-code (I4 a) = identity (I5 a a)
type-code (I5 a b) = sort (suc a)
type-code (I6 a b) = universe-arrow a (suc a)
type-code (I7 a b) = identity (I5 a zero)

type-code-exact : (s : Scheme) → classifier-term {n} (type-code s) ≡ declared-type s
type-code-exact (I1 a) = refl
type-code-exact (I2 a) = refl
type-code-exact (I3 a) = refl
type-code-exact (I4 a) = refl
type-code-exact (I5 a b) = refl
type-code-exact (I6 a b) = refl
type-code-exact (I7 a b) = refl

type-code-sort-exact : (s : Scheme)
  → classifier-type {n} (type-code s) ≡ U (type-rank s)
type-code-sort-exact (I1 a) = refl
type-code-sort-exact (I2 a) = refl
type-code-sort-exact (I3 a) = refl
type-code-sort-exact (I4 a) = refl
type-code-sort-exact (I5 a b) = refl
type-code-sort-exact (I6 a b) = refl
type-code-sort-exact (I7 a b) = refl

subject-rename : ∀ {m n} (ρ : Fin m → Fin n) (s : Scheme)
  → subject s ≡ rename ρ (subject s)
subject-rename ρ (I1 a) = refl
subject-rename ρ (I2 a) = refl
subject-rename ρ (I3 a) = refl
subject-rename ρ (I4 a) = refl
subject-rename ρ (I5 a b) = refl
subject-rename ρ (I6 a b) = refl
subject-rename ρ (I7 a b) = refl
