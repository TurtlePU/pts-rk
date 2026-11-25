{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryLiteralHeads where

-- The fixed catalogue as first-order certificate data. No native syntax,
-- typing, conversion or normalization participates in this table.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import CatalogueStages
import CatalogueBasis as Basis
import CombinatoryAnnotatedCode as A
import CombinatoryLiteralReadback as L
private variable n k r : Nat

data Telescope (n : Nat) : ∀ {k} → Ranks k → Nat → Set where
  end : ∀ {r} → L.Shape n → Telescope n [] r
  bind : ∀ {k a r} {rs : Ranks k} → L.Shape n → Telescope (suc n) rs r
    → Telescope n (a ∷ rs) r

term : {rs : Ranks k} → Telescope n rs r → L.Shape n
term (end T) = T
term (bind A ts) = L.product A (term ts)

cut : {rs : Ranks k} (ts : Telescope n rs r) (j : Fin (suc k)) (d : Nat)
  → Telescope n (take-ranks rs j) zero
cut (end T) j d = fin-cases (λ j → Telescope _ (take-ranks [] j) zero) j
  (end (L.universe d)) (λ ())
cut {rs = a ∷ rs} (bind A ts) j d = fin-cases
  (λ j → Telescope _ (take-ranks (a ∷ rs) j) zero) j
  (end (L.universe d)) (λ q → bind A (cut ts q d))

exposed : {rs : Ranks k} → Telescope n rs r → Fin (suc k) → L.Shape n
exposed (end T) e = T
exposed (bind A ts) e = fin-cases (λ _ → L.Shape _) e (L.product A (term ts)) (λ q → L.function A (exposed ts q))

domain-telescope : {rs : Ranks k} (ts : Telescope n rs r) (j : Fin k)
  → Telescope n (domain-prefix-ranks rs j) (domain-rank rs j)
domain-telescope (end T) ()
domain-telescope {rs = a ∷ rs} (bind A ts) j = fin-cases
  (λ j → Telescope _ (domain-prefix-ranks (a ∷ rs) j) (domain-rank (a ∷ rs) j)) j
  (end A) (λ q → bind A (domain-telescope ts q))

private
  v0 : L.Shape (suc n)
  v0 = L.variable-term fzero
  v1 : L.Shape (suc (suc n))
  v1 = L.variable-term (fsuc fzero)
  v2 : L.Shape (suc (suc (suc n)))
  v2 = L.variable-term (fsuc (fsuc fzero))
  v3 : L.Shape (suc (suc (suc (suc n))))
  v3 = L.variable-term (fsuc (fsuc (fsuc fzero)))
  v4 : L.Shape (suc (suc (suc (suc (suc n)))))
  v4 = L.variable-term (fsuc (fsuc (fsuc (fsuc fzero))))

  infixl 30 _·_
  _·_ : L.Shape n → L.Shape n → L.Shape n
  _·_ = L.application

fixed : (h : Basis.Atom) → Telescope n (domain-ranks h) (tail-rank h)
fixed (Basis.K a b) = bind (L.universe a) (bind (L.universe b) (bind v1 (bind v1 (end v3))))
fixed (Basis.P a b) = bind (L.universe a) (bind (L.product v0 (L.universe b)) (end (L.universe (max (suc a) b))))
fixed (Basis.S a b c) = bind (L.universe a)
  (bind (L.product v0 (L.universe b))
    (bind (L.product v1 (L.product (v1 · v0) (L.universe c)))
      (bind (L.product v2 (L.product (v2 · v0) (v2 · v1 · v0)))
        (bind (L.product v3 (v3 · v0))
          (bind v4 (end (v3 · v0 · (v1 · v0))))))))
fixed (Basis.I1 a) = bind (L.universe a) (bind v0 (end v1))
fixed (Basis.I6 a b) = bind (L.universe a) (end (L.universe (suc a)))
fixed (Basis.I7 a b) = bind (L.universe a) (bind v0 (end (L.universe zero)))
fixed (Basis.P3 a b c) = bind (L.universe a) (end (L.universe (suc (suc a))))

subject : Scheme → L.Shape n
subject (full h e) = exposed (fixed h) e
subject (sort-tail h k e d) = exposed (cut (fixed h) k d) e
subject (domain-prefix h j e) = exposed (domain-telescope (fixed h) j) e

basis-term : Basis.Atom → L.Shape n
basis-term (Basis.K a b) = L.function (L.universe a)
  (L.function (L.universe b) (L.function v1 (L.function v1 v1)))
basis-term (Basis.P a b) = L.function (L.universe a)
  (L.function (L.product v0 (L.universe b)) (L.product v1 (v1 · v0)))
basis-term (Basis.S a b c) = L.function (L.universe a)
  (L.function (L.product v0 (L.universe b))
    (L.function (L.product v1 (L.product (v1 · v0) (L.universe c)))
      (L.function (L.product v2 (L.product (v2 · v0) (v2 · v1 · v0)))
        (L.function (L.product v3 (v3 · v0))
          (L.function v4 (v2 · v0 · (v1 · v0)))))))
basis-term (Basis.I1 a) = L.function (L.universe a) (L.function v0 v0)
basis-term (Basis.I6 a b) = L.function (L.universe a) (L.product v0 (L.universe b))
basis-term (Basis.I7 a b) = L.function (L.universe a) (L.function v0 (L.universe b))
basis-term (Basis.P3 a b c) = L.function (L.universe a)
  (L.product (L.product v0 (L.universe b)) (L.universe c))

head : A.CatalogueAtom → L.Shape n
head (A.base (A.K a b)) = basis-term (Basis.K a b)
head (A.base (A.P a b)) = basis-term (Basis.P a b)
head (A.base (A.S a b c)) = basis-term (Basis.S a b c)
head (A.I1 a) = basis-term (Basis.I1 a)
head (A.I6 a b) = basis-term (Basis.I6 a b)
head (A.I7 a b) = basis-term (Basis.I7 a b)
head (A.P3 a b c) = basis-term (Basis.P3 a b c)
head (A.classifier h) = term (fixed h)
head (A.stage s) = subject s
