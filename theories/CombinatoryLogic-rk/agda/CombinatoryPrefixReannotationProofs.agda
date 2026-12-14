{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryPrefixReannotationProofs where

open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (just-inj)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-refl; ≤-trans; ≤-sucℕ; pred-≤-pred; ¬-<-zero)
open import Cubical.Data.Empty using (rec)
open import Cubical.Data.Unit using (Unit)
import CatalogueStages as S
import CombinatoryAnnotatedCode as A
open import CombinatoryPrefixReannotation
private module T = A.Syntax A.CatalogueAtom

private
  variable n : Nat

  FinCases : (n : Nat) → (P : Fin n → Set) → Fin n → Set
  FinCases zero P i = Unit
  FinCases (suc n) P i = P fzero → (∀ j → P (fsuc j)) → P i

  fin-cases : ∀ {n} (P : Fin n → Set) (i : Fin n) → FinCases n P i
  fin-cases P fzero z s = z
  fin-cases P (fsuc i) z s = s i

last-index-count : (n : Nat) → S.index (last-index n) ≡ n
last-index-count zero = refl
last-index-count (suc n) = cong suc (last-index-count n)

prefix-index-count : ∀ {n} (k : Fin (suc n)) (e : Fin (suc (S.index k)))
  → S.index (S.prefix-index k e) ≡ S.index e
prefix-index-count {zero} k = fin-cases
  (λ k → (e : Fin (suc (S.index k))) → S.index (S.prefix-index k e) ≡ S.index e) k
  (λ e → fin-cases (λ e → zero ≡ S.index e) e refl (λ ())) (λ ())
prefix-index-count {suc n} k = fin-cases
  (λ k → (e : Fin (suc (S.index k))) → S.index (S.prefix-index k e) ≡ S.index e) k
  (λ e → fin-cases (λ e → zero ≡ S.index e) e refl (λ ()))
  (λ j e → fin-cases (λ e → S.index (S.prefix-index (fsuc j) e) ≡ S.index e) e
    refl (λ q → cong suc (prefix-index-count j q)))

domain-prefix-index-count : ∀ {n} (j : Fin n) (e : Fin (suc (S.index j)))
  → S.index (S.domain-prefix-index j e) ≡ S.index e
domain-prefix-index-count {zero} ()
domain-prefix-index-count {suc n} j = fin-cases
  (λ j → (e : Fin (suc (S.index j))) → S.index (S.domain-prefix-index j e) ≡ S.index e) j
  (λ e → fin-cases (λ e → zero ≡ S.index e) e refl (λ ()))
  (λ q e → fin-cases (λ e → S.index (S.domain-prefix-index (fsuc q) e) ≡ S.index e) e
    refl (λ u → cong suc (domain-prefix-index-count q u)))

below-index-count : ∀ {n} (k : Fin (suc n)) (j : Fin (S.index k))
  → S.index (below-index k j) ≡ S.index j
below-index-count {zero} k = fin-cases
  (λ k → (j : Fin (S.index k)) → S.index (below-index k j) ≡ S.index j) k
  (λ ()) (λ ())
below-index-count {suc n} k = fin-cases
  (λ k → (j : Fin (S.index k)) → S.index (below-index k j) ≡ S.index j) k
  (λ ())
  (λ q j → fin-cases (λ j → S.index (below-index (fsuc q) j) ≡ S.index j) j
    refl (λ u → cong suc (below-index-count q u)))

domain-arity : (c : Classifier) (j : Fin (arity c))
  → arity (classifier (domain c j)) ≡ S.index j
domain-arity (original-type h) j =
  domain-prefix-index-count j (last-index (S.index j)) ∙ last-index-count (S.index j)
domain-arity (prefix-sort h k d) j =
  domain-prefix-index-count (below-index k j) (last-index (S.index (below-index k j)))
  ∙ last-index-count (S.index (below-index k j)) ∙ below-index-count k j

family-arity : (c : Classifier) (j : Fin (arity c))
  → arity (classifier (family c j)) ≡ suc (S.index j)
family-arity (original-type h) j = refl
family-arity (prefix-sort h k d) j = prefix-index-count k (fsuc j)

position-bounded : (bound offset : Nat) → offset < bound
  → Σ (Fin bound) (λ j → Σ (position bound offset ≡ just j) (λ _ → S.index j ≡ offset))
position-bounded zero offset p = rec (¬-<-zero p)
position-bounded (suc bound) zero p = fzero , refl , refl
position-bounded (suc bound) (suc offset) p with position-bounded bound offset (pred-≤-pred p)
... | j , eq , count = fsuc j , cong (S.map-maybe fsuc) eq , cong suc count

annotate-complete : (h : Head) (xs : Arguments n) → length xs ≤ arity (classifier h)
  → Σ (Code n) (λ t → annotate h xs ≡ just t)
annotate-complete h empty p = T.atom (label h) , refl
annotate-complete h (snoc xs x) p with position-bounded (arity (classifier h)) (length xs) p
... | j , pos , count with
    annotate-complete (domain (classifier h) j) xs
      (subst (length xs ≤_) (sym (domain-arity (classifier h) j ∙ count)) ≤-refl)
  | annotate-complete (family (classifier h) j) xs
      (subst (length xs ≤_) (sym (family-arity (classifier h) j ∙ cong suc count)) ≤-sucℕ)
  | annotate-complete h xs (≤-trans ≤-sucℕ p)
... | D , deq | E , eeq | f , feq = T.application a b D E f x ,
  cong (λ at → choose at step) pos ∙
  cong₂ (λ D E → join a b D E (annotate h xs) x) deq eeq ∙
  cong (λ f → join a b (just D) (just E) f x) feq
  where
  a = S.domain-rank (ranks (classifier h)) j
  b = S.suffix-rank (ranks (classifier h)) (tail-rank (classifier h)) (fsuc j)
  step = λ j → join
    (S.domain-rank (ranks (classifier h)) j)
    (S.suffix-rank (ranks (classifier h)) (tail-rank (classifier h)) (fsuc j))
    (annotate (domain (classifier h) j) xs) (annotate (family (classifier h) j) xs) (annotate h xs) x

annotate-exact : (h : Head) (xs : Arguments n) (p : length xs ≤ arity (classifier h))
  → annotate h xs ≡ just (annotated h xs)
annotate-exact h xs p with annotate-complete h xs p
... | t , eq = eq ∙ cong just (sym (cong (extract (T.atom (label h))) eq))

proof-independent : (h : Head) (xs : Arguments n)
  (p q : length xs ≤ arity (classifier h)) → annotated h xs ≡ annotated h xs
proof-independent h xs p q = refl
