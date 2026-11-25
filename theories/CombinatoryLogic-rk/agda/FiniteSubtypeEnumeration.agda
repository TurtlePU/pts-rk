{-# OPTIONS --cubical --safe --guardedness #-}
module FiniteSubtypeEnumeration where

-- Explicit finite ordinals, including the empty ordinal. Filtering never
-- chooses an inhabitant to fill a rejected slot.
open import PTSPrelude
open import Agda.Primitive using (Level; _⊔_)
open import Cubical.Foundations.Prelude using (isProp)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; suc-≤-suc; ≤-suc)
open import FiniteSyntax using (Fin; fzero; fsuc)

private variable ℓ ℓ′ : Level

Cases : (n : Nat) → (P : Fin n → Set ℓ) → Fin n → Set ℓ
Cases zero P i = P i
Cases (suc n) P i = P fzero → ((j : Fin n) → P (fsuc j)) → P i
cases : {n : Nat} (P : Fin n → Set ℓ) (i : Fin n) → Cases n P i
cases P fzero z s = z
cases P (fsuc i) z s = s i

record Enumeration (A : Set ℓ) : Set ℓ where
  constructor enumeration
  field
    cardinality : Nat
    decode : Fin cardinality → A
    encode : A → Fin cardinality
    decode-encode : (x : A) → decode (encode x) ≡ x
    encode-decode : (i : Fin cardinality) → encode (decode i) ≡ i
open Enumeration public

ordinal : (n : Nat) → Enumeration (Fin n)
ordinal n = enumeration n (λ i → i) (λ i → i) (λ _ → refl) (λ _ → refl)

decode-injective : {A : Set ℓ} (e : Enumeration A) {i j : Fin (cardinality e)}
  → decode e i ≡ decode e j → i ≡ j
decode-injective e {i} {j} p = sym (encode-decode e i) ∙ cong (encode e) p ∙ encode-decode e j

empty-cardinality : {A : Set ℓ} (e : Enumeration A) → (A → ⊥) → cardinality e ≡ zero
empty-cardinality (enumeration zero d e de ed) empty = refl
empty-cardinality (enumeration (suc n) d e de ed) empty = Empty.rec (empty (d fzero))

module Step {n : Nat} (P : Fin (suc n) → Set ℓ)
  (prop : (i : Fin (suc n)) → isProp (P i))
  (tail : Enumeration (Σ (Fin n) (λ i → P (fsuc i)))) where

  lift : Σ (Fin n) (λ i → P (fsuc i)) → Σ (Fin (suc n)) P
  lift (i , p) = fsuc i , p

  keep : P fzero → Enumeration (Σ (Fin (suc n)) P)
  keep p = enumeration (suc (cardinality tail)) down up down-up up-down
    where
    down : Fin (suc (cardinality tail)) → Σ (Fin (suc n)) P
    down i = cases (λ _ → Σ (Fin (suc n)) P) i (fzero , p)
      (λ j → lift (decode tail j))
    up : Σ (Fin (suc n)) P → Fin (suc (cardinality tail))
    up (i , q) = cases (λ i → P i → Fin (suc (cardinality tail))) i
      (λ _ → fzero) (λ j q → fsuc (encode tail (j , q))) q
    down-up : (x : Σ (Fin (suc n)) P) → down (up x) ≡ x
    down-up (i , q) = cases (λ i → (q : P i) → down (up (i , q)) ≡ (i , q)) i
      (λ q → Σ≡Prop prop refl) (λ j q → cong lift (decode-encode tail (j , q))) q
    up-down : (i : Fin (suc (cardinality tail))) → up (down i) ≡ i
    up-down i = cases (λ i → up (down i) ≡ i) i refl
      (λ j → cong fsuc (encode-decode tail j))

  skip : (P fzero → ⊥) → Enumeration (Σ (Fin (suc n)) P)
  skip not = enumeration (cardinality tail) down up down-up up-down
    where
    down : Fin (cardinality tail) → Σ (Fin (suc n)) P
    down i = lift (decode tail i)
    up : Σ (Fin (suc n)) P → Fin (cardinality tail)
    up (i , q) = cases (λ i → P i → Fin (cardinality tail)) i
      (λ q → Empty.rec (not q)) (λ j q → encode tail (j , q)) q
    down-up : (x : Σ (Fin (suc n)) P) → down (up x) ≡ x
    down-up (i , q) = cases (λ i → (q : P i) → down (up (i , q)) ≡ (i , q)) i
      (λ q → Empty.rec (not q)) (λ j q → cong lift (decode-encode tail (j , q))) q
    up-down : (i : Fin (cardinality tail)) → up (down i) ≡ i
    up-down i = encode-decode tail i

select : (n : Nat) (P : Fin n → Set ℓ)
  → ((i : Fin n) → isProp (P i))
  → ((i : Fin n) → Dec (P i)) → Enumeration (Σ (Fin n) P)
select zero P prop decide = enumeration zero (λ ()) (λ { (() , _) })
  (λ { (() , _) }) (λ ())
select (suc n) P prop decide with decide fzero
... | yes p = Step.keep P prop (select n (λ i → P (fsuc i))
    (λ i → prop (fsuc i)) (λ i → decide (fsuc i))) p
... | no not = Step.skip P prop (select n (λ i → P (fsuc i))
    (λ i → prop (fsuc i)) (λ i → decide (fsuc i))) not

select-bound : (n : Nat) (P : Fin n → Set ℓ)
  (prop : (i : Fin n) → isProp (P i)) (decide : (i : Fin n) → Dec (P i))
  → cardinality (select n P prop decide) ≤ n
select-bound zero P prop decide = zero-≤
select-bound (suc n) P prop decide with decide fzero
... | yes p = suc-≤-suc (select-bound n (λ i → P (fsuc i))
    (λ i → prop (fsuc i)) (λ i → decide (fsuc i)))
... | no not = ≤-suc (select-bound n (λ i → P (fsuc i))
    (λ i → prop (fsuc i)) (λ i → decide (fsuc i)))

module Filter {A : Set ℓ} (ambient : Enumeration A)
  (P : A → Set ℓ′) (prop : (x : A) → isProp (P x))
  (decide : (x : A) → Dec (P x)) where

  selected : Enumeration (Σ (Fin (cardinality ambient)) (λ i → P (decode ambient i)))
  selected = select (cardinality ambient) (λ i → P (decode ambient i))
    (λ i → prop (decode ambient i)) (λ i → decide (decode ambient i))

  forward : Σ (Fin (cardinality ambient)) (λ i → P (decode ambient i)) → Σ A P
  forward (i , p) = decode ambient i , p
  backward : Σ A P → Σ (Fin (cardinality ambient)) (λ i → P (decode ambient i))
  backward (x , p) = encode ambient x , subst P (sym (decode-encode ambient x)) p
  forward-backward : (x : Σ A P) → forward (backward x) ≡ x
  forward-backward (x , p) = Σ≡Prop prop (decode-encode ambient x)
  backward-forward : (x : Σ (Fin (cardinality ambient)) (λ i → P (decode ambient i)))
    → backward (forward x) ≡ x
  backward-forward (i , p) = Σ≡Prop (λ j → prop (decode ambient j)) (encode-decode ambient i)

  result : Enumeration (Σ A P)
  result = enumeration (cardinality selected)
    (λ i → forward (decode selected i)) (λ x → encode selected (backward x))
    (λ x → cong forward (decode-encode selected (backward x)) ∙ forward-backward x)
    (λ i → cong (encode selected) (backward-forward (decode selected i)) ∙ encode-decode selected i)

  bound : cardinality result ≤ cardinality ambient
  bound = select-bound (cardinality ambient) (λ i → P (decode ambient i))
    (λ i → prop (decode ambient i)) (λ i → decide (decode ambient i))

filter : {A : Set ℓ} → Enumeration A → (P : A → Set ℓ′)
  → ((x : A) → isProp (P x)) → ((x : A) → Dec (P x))
  → Enumeration (Σ A P)
filter = Filter.result
