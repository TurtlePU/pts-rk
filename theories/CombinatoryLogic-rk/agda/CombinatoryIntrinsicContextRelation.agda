{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryIntrinsicContextRelation where

-- An arity-recursive view of the same context equality. Its operations do
-- not invert indexed constructors, so they also compute on transports.
open import PTSPrelude
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
import CombinatoryAnnotatedCode as A
import CombinatoryIntrinsicCertificates as C
import CombinatoryIntrinsicEquality as E
import CombinatoryExpansionTyping as Expansion
private module Code = A.Syntax A.CatalogueAtom
private variable n : Nat

Data : Nat → Set
Data zero = Unit
Data (suc n) = Σ (C.Context n) (λ _ → Σ Nat (λ _ → Code.Code n))
data-of : C.Context n → Data n
data-of C.empty = tt
data-of (C.extend Γ r D) = Γ , r , D
from-data : {n : Nat} → Data n → C.Context n
from-data {zero} d = C.empty
from-data {suc n} (Γ , r , D) = C.extend Γ r D
exact : (Γ : C.Context n) → from-data (data-of Γ) ≡ Γ
exact C.empty = refl
exact (C.extend Γ r D) = refl

parent : C.Context (suc n) → C.Context n
parent Γ = fst (data-of Γ)
rank : C.Context (suc n) → Nat
rank Γ = fst (snd (data-of Γ))
code : C.Context (suc n) → Code.Code n
code Γ = snd (snd (data-of Γ))

Related : {n : Nat} → C.Context n → C.Context n → Set
Related {zero} Γ Δ = Unit
Related {suc n} Γ Δ =
  (rank Γ ≡ rank Δ) × Related (parent Γ) (parent Δ)
  × C.Form (parent Γ) (rank Γ) (code Γ)
  × C.Form (parent Δ) (rank Δ) (code Δ)
  × Expansion.Equal (C.expand (code Γ)) (C.expand (code Δ))

view : {Γ Δ : C.Context n} → E.Context Γ Δ → Related Γ Δ
view E.empty = tt
view (E.extend p d e eq) = refl , view p , d , e , eq

restore : (Γ Δ : C.Context n) → Related Γ Δ → E.Context Γ Δ
restore {zero} Γ Δ p = transport (λ i → E.Context (exact Γ i) (exact Δ i)) E.empty
restore {suc n} Γ Δ (ranks , p , d , e , eq) =
  let previous = restore (parent Γ) (parent Δ) p
      same = E.extend previous d
        (subst (λ r → C.Form (parent Δ) r (code Δ)) (sym ranks) e) eq
      result = subst (λ Θ → E.Context (from-data (data-of Γ)) Θ)
        (cong (λ r → C.extend (parent Δ) r (code Δ)) ranks) same
  in transport (λ i → E.Context (exact Γ i) (exact Δ i)) result

compose : {Γ Δ Θ : C.Context n} → Related Γ Δ → Related Δ Θ → Related Γ Θ
compose {zero} p q = tt
compose {suc n} (r , p , d , e , eq) (s , q , _ , f , eq′) =
  (r ∙ s) , compose p q , d , f , Expansion.transitivity eq eq′

transitive : {Γ Δ Θ : C.Context n} → E.Context Γ Δ → E.Context Δ Θ → E.Context Γ Θ
transitive {Γ = Γ} {Θ = Θ} p q = restore Γ Θ (compose (view p) (view q))
