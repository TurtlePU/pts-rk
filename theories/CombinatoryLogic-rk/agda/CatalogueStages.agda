{-# OPTIONS --cubical --safe --guardedness #-}
module CatalogueStages where

-- A finite family of telescope shapes with only rank/universe parameters.
-- Every prefix/exposure position is bounded DATA; no arbitrary term, type,
-- typing proof or desired abstraction enters a source atom's parameters.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
import CatalogueBasis as Basis
open import Cubical.Data.Unit using (Unit)

FinCases : (n : Nat) → (P : Fin n → Set) → Fin n → Set
FinCases zero P i = Unit
FinCases (suc n) P i = P fzero → (∀ j → P (fsuc j)) → P i

fin-cases : ∀ {n} (P : Fin n → Set) (i : Fin n) → FinCases n P i
fin-cases P fzero z s = z
fin-cases P (fsuc i) z s = s i

arity : Basis.Atom → Nat
arity (Basis.K a b) = 4
arity (Basis.P a b) = 2
arity (Basis.S a b c) = 6
arity (Basis.I1 a) = 2
arity (Basis.I6 a b) = 1
arity (Basis.I7 a b) = 2
arity (Basis.P3 a b c) = 1

index : ∀ {n} → Fin n → Nat
index fzero = zero
index (fsuc i) = suc (index i)

-- Embed an exposure position of a prefix into the original telescope.
prefix-index : ∀ {n} (k : Fin (suc n)) → Fin (suc (index k)) → Fin (suc n)
prefix-index {zero} k = fin-cases (λ k → Fin (suc (index k)) → Fin 1) k
  (λ _ → fzero) (λ ())
prefix-index {suc n} k = fin-cases
  (λ k → Fin (suc (index k)) → Fin (suc (suc n))) k
  (λ _ → fzero)
  (λ j e → fin-cases (λ _ → Fin (suc (suc n))) e fzero
    (λ q → fsuc (prefix-index j q)))

data Ranks : Nat → Set where
  [] : Ranks zero
  _∷_ : ∀ {n} → Nat → Ranks n → Ranks (suc n)
infixr 20 _∷_

domain-ranks : (h : Basis.Atom) → Ranks (arity h)
domain-ranks (Basis.K a b) = 0 ∷ 0 ∷ a ∷ b ∷ []
domain-ranks (Basis.P a b) = 0 ∷ suc a ∷ []
domain-ranks (Basis.S a b c) = 0 ∷ suc a ∷ max (suc a) (suc b)
  ∷ max (suc a) (max (suc b) c) ∷ max (suc a) b ∷ a ∷ []
domain-ranks (Basis.I1 a) = 0 ∷ a ∷ []
domain-ranks (Basis.I6 a b) = 0 ∷ []
domain-ranks (Basis.I7 a b) = 0 ∷ a ∷ []
domain-ranks (Basis.P3 a b c) = 0 ∷ []

tail-rank : Basis.Atom → Nat
tail-rank (Basis.K a b) = a
tail-rank (Basis.P a b) = zero
tail-rank (Basis.S a b c) = c
tail-rank (Basis.I1 a) = a
tail-rank (Basis.I6 a b) = zero
tail-rank (Basis.I7 a b) = zero
tail-rank (Basis.P3 a b c) = zero

product-rank : ∀ {n} → Ranks n → Nat → Nat
product-rank [] r = r
product-rank (a ∷ rs) r = max (suc a) (product-rank rs r)

take-ranks : ∀ {n} (rs : Ranks n) (k : Fin (suc n)) → Ranks (index k)
take-ranks [] k = fin-cases (λ k → Ranks (index k)) k [] (λ ())
take-ranks (a ∷ rs) k = fin-cases (λ k → Ranks (index k)) k []
  (λ j → a ∷ take-ranks rs j)

suffix-rank : ∀ {n} (rs : Ranks n) → Nat → Fin (suc n) → Nat
suffix-rank [] r e = r
suffix-rank (a ∷ rs) r e = fin-cases (λ _ → Nat) e
  (max (suc a) (product-rank rs r)) (suffix-rank rs r)

prefix-rank : ∀ {n} (rs : Ranks n) → Fin (suc n) → Nat
prefix-rank rs e = product-rank (take-ranks rs e) zero

prefix-rank-compose : ∀ {n} (rs : Ranks n) (k : Fin (suc n)) (e : Fin (suc (index k)))
  → prefix-rank (take-ranks rs k) e ≡ prefix-rank rs (prefix-index k e)
prefix-rank-compose [] k = fin-cases
  (λ k → (e : Fin (suc (index k))) → prefix-rank (take-ranks [] k) e
    ≡ prefix-rank [] (prefix-index k e)) k
  (λ e → fin-cases (λ e → prefix-rank [] e ≡ zero) e refl (λ ())) (λ ())
prefix-rank-compose (a ∷ rs) k = fin-cases
  (λ k → (e : Fin (suc (index k))) → prefix-rank (take-ranks (a ∷ rs) k) e
    ≡ prefix-rank (a ∷ rs) (prefix-index k e)) k
  (λ e → fin-cases (λ e → prefix-rank [] e ≡ zero) e refl (λ ()))
  (λ j e → fin-cases
    (λ e → prefix-rank (a ∷ take-ranks rs j) e
      ≡ prefix-rank (a ∷ rs) (prefix-index (fsuc j) e)) e
    refl (λ q → cong (max (suc a)) (prefix-rank-compose rs j q)))

domain-prefix-ranks : ∀ {n} (rs : Ranks n) (j : Fin n) → Ranks (index j)
domain-prefix-ranks [] ()
domain-prefix-ranks (a ∷ rs) j = fin-cases (λ j → Ranks (index j)) j []
  (λ q → a ∷ domain-prefix-ranks rs q)

domain-rank : ∀ {n} → Ranks n → Fin n → Nat
domain-rank [] ()
domain-rank (a ∷ rs) j = fin-cases (λ _ → Nat) j a (domain-rank rs)

domain-prefix-index : ∀ {n} (j : Fin n) → Fin (suc (index j)) → Fin (suc n)
domain-prefix-index {zero} ()
domain-prefix-index {suc n} j = fin-cases
  (λ j → Fin (suc (index j)) → Fin (suc (suc n))) j
  (λ _ → fzero)
  (λ q e → fin-cases (λ _ → Fin (suc (suc n))) e fzero
    (λ u → fsuc (domain-prefix-index q u)))

domain-prefix-rank : ∀ {n} (rs : Ranks n) (j : Fin n) (e : Fin (suc (index j)))
  → prefix-rank (domain-prefix-ranks rs j) e ≡ prefix-rank rs (domain-prefix-index j e)
domain-prefix-rank [] ()
domain-prefix-rank (a ∷ rs) j = fin-cases
  (λ j → (e : Fin (suc (index j))) → prefix-rank (domain-prefix-ranks (a ∷ rs) j) e
    ≡ prefix-rank (a ∷ rs) (domain-prefix-index j e)) j
  (λ e → fin-cases (λ e → prefix-rank [] e ≡ zero) e refl (λ ()))
  (λ q e → fin-cases
    (λ e → prefix-rank (a ∷ domain-prefix-ranks rs q) e
      ≡ prefix-rank (a ∷ rs) (domain-prefix-index (fsuc q) e)) e refl
    (λ u → cong (max (suc a)) (domain-prefix-rank rs q u)))

data Scheme : Set where
  full : (h : Basis.Atom) → Fin (suc (arity h)) → Scheme
  sort-tail : (h : Basis.Atom) (k : Fin (suc (arity h)))
    → Fin (suc (index k)) → Nat → Scheme
  domain-prefix : (h : Basis.Atom) (j : Fin (arity h))
    → Fin (suc (index j)) → Scheme

map-maybe : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
map-maybe f nothing = nothing
map-maybe f (just x) = just (f x)

advance : ∀ {n} → Fin (suc n) → Maybe (Fin (suc n))
advance {zero} e = nothing
advance {suc n} e = fin-cases (λ _ → Maybe (Fin (suc (suc n)))) e
  (just (fsuc fzero)) (λ q → map-maybe fsuc (advance q))

exposure-code : Scheme → Maybe Scheme
exposure-code (full h e) = map-maybe (full h) (advance e)
exposure-code (sort-tail h k e d) = map-maybe (λ q → sort-tail h k q d) (advance e)
exposure-code (domain-prefix h j e) = map-maybe (domain-prefix h j) (advance e)

-- The following tables are pure rank/finite data, shared with the source
-- typing rules and native interpretation without importing either one.
type-rank : Scheme → Nat
type-rank (full h e) = prefix-rank (domain-ranks h) e
type-rank (sort-tail h k e d) = prefix-rank (take-ranks (domain-ranks h) k) e
type-rank (domain-prefix h j e) = prefix-rank (domain-prefix-ranks (domain-ranks h) j) e

classifier-code : Scheme → Scheme
classifier-code (full h e) = sort-tail h e fzero (suffix-rank (domain-ranks h) (tail-rank h) e)
classifier-code (sort-tail h k e d) = sort-tail h (prefix-index k e) fzero
  (suffix-rank (take-ranks (domain-ranks h) k) zero e)
classifier-code (domain-prefix h j e) = sort-tail h (domain-prefix-index j e) fzero
  (suffix-rank (domain-prefix-ranks (domain-ranks h) j) (domain-rank (domain-ranks h) j) e)
