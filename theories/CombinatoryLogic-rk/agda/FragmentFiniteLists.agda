{-# OPTIONS --cubical --safe --guardedness #-}
module FragmentFiniteLists where

-- Finite exhaustive lists and their computed maxima. Lists may contain
-- duplicates; coverage, not unproved injectivity, is the contract here.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.List.Base public using (List; []; _∷_; _++_; map)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Empty as Empty using (⊥)
open import CombinatoryCodeHeight using (max-left; max-right)
import CatalogueStages as St
private variable A B : Set
private variable x y : A
private variable xs ys : List A

data _∈_ {A : Set} (x : A) : List A → Set where
  here : ∀ {y xs} → x ≡ y → x ∈ (y ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)
infix 4 _∈_

left : x ∈ xs → x ∈ (xs ++ ys)
left (here p) = here p
left (there p) = there (left p)
right : (xs : List A) → x ∈ ys → x ∈ (xs ++ ys)
right [] p = p
right (_ ∷ xs) p = there (right xs p)

mapped : (f : A → B) → x ∈ xs → f x ∈ map f xs
mapped f (here p) = here (cong f p)
mapped f (there p) = there (mapped f p)

bind : List A → (A → List B) → List B
bind [] f = []
bind (x ∷ xs) f = f x ++ bind xs f

bound : {A B : Set} {x : A} {y : B} {xs : List A}
  → (f : A → List B) → x ∈ xs → y ∈ f x → y ∈ bind xs f
bound f (here p) q = left (subst (λ x → _ ∈ f x) p q)
bound f (there p) q = right _ (bound f p q)

one : A → List A
one x = x ∷ []

combine : {A B C : Set} → (A → B → C) → List A → List B → List C
combine f xs ys = bind xs (λ x → map (f x) ys)
combined : {A B C : Set} (f : A → B → C) {x : A} {y : B} {xs : List A} {ys : List B}
  → x ∈ xs → y ∈ ys → f x y ∈ combine f xs ys
combined f p q = bound _ p (mapped _ q)

numbers : Nat → List Nat
numbers zero = one zero
numbers (suc n) = zero ∷ map suc (numbers n)
number : (n k : Nat) → k ≤ n → k ∈ numbers n
number zero zero p = here refl
number (suc n) zero p = here refl
number zero (suc k) p = Empty.rec (¬-<-zero p)
number (suc n) (suc k) p = there (mapped suc (number n k (pred-≤-pred p)))

indices : (n : Nat) → List (Fin n)
indices zero = []
indices (suc n) = fzero ∷ map fsuc (indices n)
index : ∀ {n} (i : Fin n) → i ∈ indices n
index {zero} ()
index {suc n} i = St.fin-cases (λ i → i ∈ indices (suc n)) i
  (here refl) (λ j → there (mapped fsuc (index j)))

maximum : (A → Nat) → List A → Nat
maximum f [] = zero
maximum f (x ∷ xs) = max (f x) (maximum f xs)
maximum-bound : (f : A → Nat) → x ∈ xs → f x ≤ maximum f xs
maximum-bound f (here {y = y} {xs = xs} p) =
  subst (λ k → k ≤ max (f y) (maximum f xs)) (sym (cong f p)) (max-left (f y) (maximum f xs))
maximum-bound f (there p) = ≤-trans (maximum-bound f p) (max-right _ _)

cons-function : ∀ {n} → A → (Fin n → A) → Fin (suc n) → A
cons-function x f i = St.fin-cases (λ _ → _) i x f
functions : (n : Nat) → List A → List (Fin n → A)
functions zero xs = one (λ ())
functions (suc n) xs = combine cons-function xs (functions n xs)
function : (n : Nat) (xs : List A) (f : Fin n → A)
  → (∀ i → f i ∈ xs) → f ∈ functions n xs
function zero xs f p = here (funExt (λ ()))
function (suc n) xs f p = subst (_∈ functions (suc n) xs)
  (funExt (λ i → St.fin-cases (λ i → cons-function (f fzero) (λ j → f (fsuc j)) i ≡ f i) i refl (λ _ → refl)))
  (combined cons-function (p fzero) (function n xs (λ j → f (fsuc j)) (λ j → p (fsuc j))))
