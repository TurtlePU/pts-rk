{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRawExpansionData where

-- Total proof-side interpretation of arbitrary certificate fields. The
-- computational presentations are unchanged. Unknown shapes receive U0;
-- every actual five-constructor expansion retains all annotations exactly.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import BoundedReduction as R
import CombinatoryExpansionTyping as E
import CombinatoryExpansionActions as A
import CombinatoryDataTree as D
private variable n m : Nat

pattern z = D.leaf
pattern s x = D.node D.leaf x
pattern f1 x = D.node x D.leaf
pattern f2 x y = D.node x (D.node y D.leaf)
pattern tag0 xs = D.node z xs
pattern tag1 xs = D.node (s z) xs
pattern tag2 xs = D.node (s (s z)) xs
pattern tag3 xs = D.node (s (s (s z))) xs
pattern tag4 xs = D.node (s (s (s (s z)))) xs
pattern tag5 xs = D.node (s (s (s (s (s z))))) xs

number : D.Tree → Nat
number z = zero
number (s t) = suc (number t)
number _ = zero
number-quoted : (r : Nat) → number (D.number r) ≡ r
number-quoted zero = refl
number-quoted (suc r) = cong suc (number-quoted r)

data Term : Set where
  universe : Nat → Term
  free : Nat → Term
  product function application : Term → Term → Term

decode : D.Tree → Term
decode (tag0 (f1 r)) = universe (number r)
decode (tag2 (f1 i)) = free (number i)
decode (tag3 (f2 f x)) = application (decode f) (decode x)
decode (tag4 (f2 A t)) = function (decode A) (decode t)
decode (tag5 (f2 A B)) = product (decode A) (decode B)
decode _ = universe zero

Environment : Nat → Set
Environment n = Nat → E.Shape n

canonical : (n : Nat) → Environment n
canonical zero i = R.U zero
canonical (suc n) zero = R.var fzero
canonical (suc n) (suc i) = R.shift (canonical n i)

lift : Environment n → Environment (suc n)
lift ν zero = R.var fzero
lift ν (suc i) = R.shift (ν i)

read : Environment n → Term → E.Shape n
read ν (universe r) = R.U r
read ν (free i) = ν i
read ν (product A B) = R.pi (read ν A) (read (lift ν) B)
read ν (function A t) = R.lam (read ν A) (read (lift ν) t)
read ν (application f x) = R.app (read ν f) (read ν x)

lift-cong : (ν μ : Environment n) → (∀ i → ν i ≡ μ i)
  → ∀ i → lift ν i ≡ lift μ i
lift-cong ν μ h zero = refl
lift-cong ν μ h (suc i) = cong R.shift (h i)

read-cong : (ν μ : Environment n) → (∀ i → ν i ≡ μ i)
  → (t : Term) → read ν t ≡ read μ t
read-cong ν μ h (universe r) = refl
read-cong ν μ h (free i) = h i
read-cong ν μ h (product A B) = cong₂ R.pi (read-cong ν μ h A)
  (read-cong (lift ν) (lift μ) (lift-cong ν μ h) B)
read-cong ν μ h (function A t) = cong₂ R.lam (read-cong ν μ h A)
  (read-cong (lift ν) (lift μ) (lift-cong ν μ h) t)
read-cong ν μ h (application f x) = cong₂ R.app (read-cong ν μ h f) (read-cong ν μ h x)

lift-rename : (ρ : Fin n → Fin m) (ν : Environment n)
  → ∀ i → R.rename (R.liftRenaming ρ) (lift ν i) ≡ lift (λ j → R.rename ρ (ν j)) i
lift-rename ρ ν zero = refl
lift-rename ρ ν (suc i) = A.rename-shift ρ (ν i)

read-rename : (ρ : Fin n → Fin m) (ν : Environment n) (t : Term)
  → R.rename ρ (read ν t) ≡ read (λ i → R.rename ρ (ν i)) t
read-rename ρ ν (universe r) = refl
read-rename ρ ν (free i) = refl
read-rename ρ ν (product A B) = cong₂ R.pi (read-rename ρ ν A)
  (read-rename (R.liftRenaming ρ) (lift ν) B ∙ read-cong _ _ (lift-rename ρ ν) B)
read-rename ρ ν (function A t) = cong₂ R.lam (read-rename ρ ν A)
  (read-rename (R.liftRenaming ρ) (lift ν) t ∙ read-cong _ _ (lift-rename ρ ν) t)
read-rename ρ ν (application f x) = cong₂ R.app (read-rename ρ ν f) (read-rename ρ ν x)

lift-replace : (σ : Fin n → E.Shape m) (ν : Environment n)
  → ∀ i → R.replace (R.liftSubstitution σ) (lift ν i) ≡ lift (λ j → R.replace σ (ν j)) i
lift-replace σ ν zero = refl
lift-replace σ ν (suc i) = A.replace-shift σ (ν i)

read-replace : (σ : Fin n → E.Shape m) (ν : Environment n) (t : Term)
  → R.replace σ (read ν t) ≡ read (λ i → R.replace σ (ν i)) t
read-replace σ ν (universe r) = refl
read-replace σ ν (free i) = refl
read-replace σ ν (product A B) = cong₂ R.pi (read-replace σ ν A)
  (read-replace (R.liftSubstitution σ) (lift ν) B ∙ read-cong _ _ (lift-replace σ ν) B)
read-replace σ ν (function A t) = cong₂ R.lam (read-replace σ ν A)
  (read-replace (R.liftSubstitution σ) (lift ν) t ∙ read-cong _ _ (lift-replace σ ν) t)
read-replace σ ν (application f x) = cong₂ R.app (read-replace σ ν f) (read-replace σ ν x)

liftNat : (Nat → Nat) → Nat → Nat
liftNat ρ zero = zero
liftNat ρ (suc i) = suc (ρ i)

rename : (Nat → Nat) → Term → Term
rename ρ (universe r) = universe r
rename ρ (free i) = free (ρ i)
rename ρ (product A B) = product (rename ρ A) (rename (liftNat ρ) B)
rename ρ (function A t) = function (rename ρ A) (rename (liftNat ρ) t)
rename ρ (application f x) = application (rename ρ f) (rename ρ x)

lift-renaming : (ν : Environment n) (ρ : Nat → Nat)
  → ∀ i → lift ν (liftNat ρ i) ≡ lift (λ j → ν (ρ j)) i
lift-renaming ν ρ zero = refl
lift-renaming ν ρ (suc i) = refl

read-renaming : (ν : Environment n) (ρ : Nat → Nat) (t : Term)
  → read ν (rename ρ t) ≡ read (λ i → ν (ρ i)) t
read-renaming ν ρ (universe r) = refl
read-renaming ν ρ (free i) = refl
read-renaming ν ρ (product A B) = cong₂ R.pi (read-renaming ν ρ A)
  (read-renaming (lift ν) (liftNat ρ) B ∙ read-cong _ _ (lift-renaming ν ρ) B)
read-renaming ν ρ (function A t) = cong₂ R.lam (read-renaming ν ρ A)
  (read-renaming (lift ν) (liftNat ρ) t ∙ read-cong _ _ (lift-renaming ν ρ) t)
read-renaming ν ρ (application f x) = cong₂ R.app (read-renaming ν ρ f) (read-renaming ν ρ x)

liftTerms : (Nat → Term) → Nat → Term
liftTerms σ zero = free zero
liftTerms σ (suc i) = rename suc (σ i)

replace : (Nat → Term) → Term → Term
replace σ (universe r) = universe r
replace σ (free i) = σ i
replace σ (product A B) = product (replace σ A) (replace (liftTerms σ) B)
replace σ (function A t) = function (replace σ A) (replace (liftTerms σ) t)
replace σ (application f x) = application (replace σ f) (replace σ x)

lift-replacement : (ν : Environment n) (σ : Nat → Term)
  → ∀ i → read (lift ν) (liftTerms σ i) ≡ lift (λ j → read ν (σ j)) i
lift-replacement ν σ zero = refl
lift-replacement ν σ (suc i) = read-renaming (lift ν) suc (σ i) ∙ sym (read-rename fsuc ν (σ i))

read-replacement : (ν : Environment n) (σ : Nat → Term) (t : Term)
  → read ν (replace σ t) ≡ read (λ i → read ν (σ i)) t
read-replacement ν σ (universe r) = refl
read-replacement ν σ (free i) = refl
read-replacement ν σ (product A B) = cong₂ R.pi (read-replacement ν σ A)
  (read-replacement (lift ν) (liftTerms σ) B ∙ read-cong _ _ (lift-replacement ν σ) B)
read-replacement ν σ (function A t) = cong₂ R.lam (read-replacement ν σ A)
  (read-replacement (lift ν) (liftTerms σ) t ∙ read-cong _ _ (lift-replacement ν σ) t)
read-replacement ν σ (application f x) = cong₂ R.app (read-replacement ν σ f) (read-replacement ν σ x)

single : Term → Nat → Term
single t zero = t
single t (suc i) = free i

single-read : (ν : Environment n) (x : Term)
  → ∀ i → R.substitute (lift ν i) (read ν x) ≡ read ν (single x i)
single-read ν x zero = refl
single-read ν x (suc i) = A.substitute-shift (ν i) (read ν x)

read-single : (ν : Environment n) (t x : Term)
  → read ν (replace (single x) t) ≡ R.substitute (read (lift ν) t) (read ν x)
read-single ν t x = read-replacement ν (single x) t
  ∙ sym (read-cong _ _ (single-read ν x) t)
  ∙ sym (read-replace (R.single (read ν x)) (lift ν) t)

ren-env : D.Tree → Nat → Nat
ren-env (tag0 z) = suc
ren-env (tag1 (f1 ρ)) = liftNat (ren-env ρ)
ren-env _ = λ i → i

tuple : D.Tree → Nat → Term
tuple z i = universe zero
tuple (D.node t ts) zero = decode t
tuple (D.node t ts) (suc i) = tuple ts i

substitution : D.Tree → Nat → Term
substitution (tag0 (f1 t)) = single (decode t)
substitution (tag1 (f1 σ)) = liftTerms (substitution σ)
substitution (tag2 (f1 ts)) = tuple ts
substitution _ = free
