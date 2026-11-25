{-# OPTIONS --cubical --safe --guardedness #-}
module DependentHereditaryMeasure where

-- A checked recursion measure for two hereditary operations. This does not
-- assert closure of every source expression under strong normalization.
open import PTSPrelude
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Nat.Order using (_<_; <-wellfounded)
open import Cubical.Induction.WellFounded using (Acc; acc; WellFounded)
import BoundedReduction as Raw
import NativeTyping as Native
import NativeRanks as Ranks
open import DependentBracketImages
open import DependentStrongImages

Measure : Set
Measure = Nat × Nat

_≺_ : Measure → Measure → Set
(r , m) ≺ (s , n) = (r < s) ⊎ ((r ≡ s) × (m < n))

lower-rank : ∀ {r s m n} → r < s → (r , m) ≺ (s , n)
lower-rank = inl

smaller-body : ∀ {r m n} → m < n → (r , m) ≺ (r , n)
smaller-body less = inr (refl , less)

private
  rank-accessible : (r : Nat) → Acc _<_ r → (m : Nat) → Acc _≺_ (r , m)
  rank-accessible r (acc down-rank) m = body-accessible m (<-wellfounded m)
    where
    body-accessible : (m : Nat) → Acc _<_ m → Acc _≺_ (r , m)
    body-accessible m (acc down-body) = acc descend
      where
      descend : (v : Measure) → v ≺ (r , m) → Acc _≺_ v
      descend (q , size) (inl less) = rank-accessible q (down-rank q less) size
      descend (q , size) (inr (same-rank , less)) =
        subst (λ j → Acc _≺_ (j , size)) (sym same-rank)
          (body-accessible size (down-body size less))

measure-wellfounded : WellFounded _≺_
measure-wellfounded (r , m) = rank-accessible r (<-wellfounded r) m

-- The actual binder-free parser supplies the structurally decreasing call.
opening-call : ∀ {n} {A f : Code n} {b : Code (suc n)} (r : Nat) (p : Image A f b)
  → (r , nodes (open-image p)) ≺ (r , nodes f)
opening-call r p = smaller-body (open-smaller p)

-- Substitution can increase size arbitrarily. Its next semantic rank is
-- proved lower; this is the first lexicographic component, independently of
-- the size of the actual generated binder-free program.
application-call : ∀ {n} {Γ : Native.Context n} {A f x : Code n}
  {b : Code (suc n)} {D : Native.Term n} {E : Native.Term (suc n)} {r : Nat}
  → Native.WellFormed Γ → (p : Image A f b)
  → (nA : Strong A) → (nb : Strong b) → (nx : Strong x)
  → Native.Typ Γ (readback (function p nA nb)) (Raw.pi D E)
  → Native.Typ Γ (readback nx) D
  → Ranks.TypeRank Γ (readback (function p nA nb)) r
  → Σ Nat (λ q → Native.RedexBound Γ
      (Raw.substitute (readback nb) (readback nx)) q ×
      ((q , nodes (apply-image p x)) ≺ (r , nodes f)))
application-call wf p nA nb nx hf hx hr
  with hereditary-rank-drop wf p nA nb nx hf hx hr
... | q , less , bound = q , bound , lower-rank less
