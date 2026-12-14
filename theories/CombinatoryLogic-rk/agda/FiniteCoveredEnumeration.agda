{-# OPTIONS --cubical --safe --guardedness #-}
module FiniteCoveredEnumeration where

-- Deduplicate an exhaustive list while filtering its accepted values.
-- Coverage is the only assumption on the list: rejected, repeated and
-- oversized candidates do not become elements of the resulting ordinal.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (isProp)
open import Cubical.Foundations.HLevels using (isPropΠ; isPropΣ)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete)
open import Cubical.Data.List.Base using (length)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; suc-≤-suc; ≤-suc)
open import FiniteSyntax using (Fin; fzero; fsuc)
open import FiniteSubtypeEnumeration
open import FragmentFiniteLists using (List; []; _∷_; _∈_; here; there)

module Without {A : Set} (head : A) (P : A → Set)
  (prop : (x : A) → isProp (P x)) where
  Predicate : A → Set
  Predicate x = Σ (P x) (λ _ → head ≡ x → ⊥)
  proposition : (x : A) → isProp (Predicate x)
  proposition x = isPropΣ (prop x) (λ _ → isPropΠ (λ _ → isProp⊥))
  decision : Discrete A → ((x : A) → Dec (P x)) → (x : A) → Dec (Predicate x)
  decision equality decide x with decide x | equality head x
  ... | no not | _ = no (λ p → not (fst p))
  ... | yes p | yes e = no (λ q → snd q e)
  ... | yes p | no not = yes (p , not)

module Adjoin {A : Set} (head : A) (P : A → Set)
  (prop : (x : A) → isProp (P x)) (known : P head)
  (equality : Discrete A) (tail : Enumeration (Σ A (Without.Predicate head P prop))) where

  forget : Σ A (Without.Predicate head P prop) → Σ A P
  forget (x , p , not) = x , p
  down : Fin (suc (cardinality tail)) → Σ A P
  down i = cases (λ _ → Σ A P) i (head , known) (λ j → forget (decode tail j))
  up : Σ A P → Fin (suc (cardinality tail))
  up (x , p) with equality head x
  ... | yes e = fzero
  ... | no not = fsuc (encode tail (x , p , not))
  down-up : (x : Σ A P) → down (up x) ≡ x
  down-up (x , p) with equality head x
  ... | yes e = Σ≡Prop prop e
  ... | no not = cong forget (decode-encode tail (x , p , not))
  zero-proof : up (down fzero) ≡ fzero
  zero-proof with equality head head
  ... | yes e = refl
  ... | no not = Empty.rec (not refl)
  successor-proof : (i : Fin (cardinality tail)) → up (down (fsuc i)) ≡ fsuc i
  successor-proof i with equality head (fst (decode tail i))
  ... | yes e = Empty.rec (snd (snd (decode tail i)) e)
  ... | no not = cong fsuc
    (cong (encode tail) (Σ≡Prop (Without.proposition head P prop) refl)
      ∙ encode-decode tail i)
  up-down : (i : Fin (suc (cardinality tail))) → up (down i) ≡ i
  up-down i = cases (λ i → up (down i) ≡ i) i zero-proof successor-proof

  result : Enumeration (Σ A P)
  result = enumeration (suc (cardinality tail)) down up down-up up-down

private
  MemberView : {A : Set} → A → List A → Set
  MemberView x [] = ⊥
  MemberView x (y ∷ ys) = (x ≡ y) ⊎ (x ∈ ys)
  member-view : {A : Set} {x : A} {xs : List A} → x ∈ xs → MemberView x xs
  member-view (here e) = inl e
  member-view (there p) = inr p
  empty-member : {A : Set} {x : A} → x ∈ [] → ⊥
  empty-member = member-view
  empty-enumeration : {A : Set} (P : A → Set)
    → ((x : A) → P x → x ∈ []) → Enumeration (Σ A P)
  empty-enumeration P cover = enumeration zero (λ ())
    (λ { (x , p) → Empty.rec (empty-member (cover x p)) })
    (λ { (x , p) → Empty.rec (empty-member (cover x p)) }) (λ ())

  without-head : {A : Set} {head x : A} {xs : List A}
    → (head ≡ x → ⊥) → x ∈ (head ∷ xs) → x ∈ xs
  without-head not p with member-view p
  ... | inl e = Empty.rec (not (sym e))
  ... | inr q = q

  rejected-head : {A : Set} {head x : A} {xs : List A}
    → (P : A → Set) → (P head → ⊥) → P x → x ∈ (head ∷ xs) → x ∈ xs
  rejected-head P not p q with member-view q
  ... | inl e = Empty.rec (not (subst P e p))
  ... | inr r = r

from-list : {A : Set} (xs : List A) → Discrete A
  → (P : A → Set) → ((x : A) → isProp (P x))
  → ((x : A) → Dec (P x))
  → ((x : A) → P x → x ∈ xs) → Enumeration (Σ A P)
from-list [] equality P prop decide cover = empty-enumeration P cover
from-list (head ∷ xs) equality P prop decide cover with decide head
... | yes p = Adjoin.result head P prop p equality
  (from-list xs equality (Without.Predicate head P prop) (Without.proposition head P prop)
    (Without.decision head P prop equality decide)
    (λ x q → without-head (snd q) (cover x (fst q))))
... | no not = from-list xs equality P prop decide
  (λ x p → rejected-head P not p (cover x p))

from-list-bound : {A : Set} (xs : List A) (equality : Discrete A)
  (P : A → Set) (prop : (x : A) → isProp (P x))
  (decide : (x : A) → Dec (P x)) (cover : (x : A) → P x → x ∈ xs)
  → cardinality (from-list xs equality P prop decide cover) ≤ length xs
from-list-bound [] equality P prop decide cover = zero-≤
from-list-bound (head ∷ xs) equality P prop decide cover with decide head
... | yes p = suc-≤-suc
  (from-list-bound xs equality (Without.Predicate head P prop) (Without.proposition head P prop)
    (Without.decision head P prop equality decide)
    (λ x q → without-head (snd q) (cover x (fst q))))
... | no not = ≤-suc (from-list-bound xs equality P prop decide
  (λ x p → rejected-head P not p (cover x p)))
