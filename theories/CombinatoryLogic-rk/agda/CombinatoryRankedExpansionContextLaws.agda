{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRankedExpansionContextLaws where

-- Arity-recursive context equality operations avoid indexed matching at
-- fixed endpoints, and retain the declaration rank and both typing proofs.
open import PTSPrelude
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
import BoundedReduction as Raw
import CombinatoryExpansionTyping as E
open import CombinatoryRankedExpansionContexts
private variable n : Nat

Data : Nat → Set
Data zero = Unit
Data (suc n) = Σ (Context n) (λ _ → Σ Nat (λ _ → E.Shape n))
view : Context n → Data n
view empty = tt
view (extend Γ r A) = Γ , r , A
restore : {n : Nat} → Data n → Context n
restore {zero} d = empty
restore {suc n} (Γ , r , A) = extend Γ r A
exact : (Γ : Context n) → restore (view Γ) ≡ Γ
exact empty = refl
exact (extend Γ r A) = refl
parent : Context (suc n) → Context n
parent Γ = fst (view Γ)
rank : Context (suc n) → Nat
rank Γ = fst (snd (view Γ))
code : Context (suc n) → E.Shape n
code Γ = snd (snd (view Γ))

Related : {n : Nat} → Context n → Context n → Set
Related {zero} Γ Δ = Unit
Related {suc n} Γ Δ = (rank Γ ≡ rank Δ) × Related (parent Γ) (parent Δ)
  × E.Typing (erase (parent Γ)) (code Γ) (Raw.U (rank Γ))
  × E.Typing (erase (parent Δ)) (code Δ) (Raw.U (rank Δ))
  × E.Equal (code Γ) (code Δ)
related : {Γ Δ : Context n} → Equal Γ Δ → Related Γ Δ
related empty = tt
related (extend e p q h) = refl , related e , p , q , h
equal : (Γ Δ : Context n) → Related Γ Δ → Equal Γ Δ
equal {zero} Γ Δ p = transport (λ i → Equal (exact Γ i) (exact Δ i)) empty
equal {suc n} Γ Δ (r , e , p , q , h) =
  let previous = equal (parent Γ) (parent Δ) e
      same = extend previous p
        (subst (λ r → E.Typing (erase (parent Δ)) (code Δ) (Raw.U r)) (sym r) q) h
      adjusted = subst (Equal (restore (view Γ))) (cong (λ r → extend (parent Δ) r (code Δ)) r) same
  in transport (λ i → Equal (exact Γ i) (exact Δ i)) adjusted
compose : {Γ Δ Θ : Context n} → Related Γ Δ → Related Δ Θ → Related Γ Θ
compose {zero} p q = tt
compose {suc n} (r , e , p , q , h) (s , f , _ , u , k) =
  (r ∙ s) , compose e f , p , u , E.transitivity h k
transitivity : {Γ Δ Θ : Context n} → Equal Γ Δ → Equal Δ Θ → Equal Γ Θ
transitivity {Γ = Γ} {Θ = Θ} e f = equal Γ Θ (compose (related e) (related f))
