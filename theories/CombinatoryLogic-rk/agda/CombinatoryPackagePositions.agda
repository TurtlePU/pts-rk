{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryPackagePositions where

-- The data-only position parser supplies the precise shorter prefix
-- position and the bound used by the executable reannotator.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (just-inj; ¬nothing≡just)
open import Cubical.Data.Empty using (rec)
open import Cubical.Data.Nat.Order using (_≤_; _<_; zero-≤; suc-≤-suc; pred-≤-pred)
open import Cubical.Data.Sigma using (_×_)
import CatalogueStages as St
import CombinatoryPrefixReannotation as P
import CombinatoryTypedPackages as Q
import StrongCombinatory as C

position-sound : (bound offset : Nat) (j : Fin bound)
  → P.position bound offset ≡ just j → (St.index j ≡ offset) × (offset < bound)
position-sound zero offset ()
position-sound (suc bound) zero j p = cong St.index (sym (just-inj _ _ p)) , suc-≤-suc zero-≤
position-sound (suc bound) (suc offset) j p =
  step (P.position bound offset) refl p
  where
  step : (m : Maybe (Fin bound)) → P.position bound offset ≡ m
    → St.map-maybe fsuc m ≡ just j → (St.index j ≡ suc offset) × (suc offset < suc bound)
  step nothing q p = rec (¬nothing≡just p)
  step (just k) q p = cong St.index (sym (just-inj _ _ p)) ∙ cong suc (fst smaller) , suc-≤-suc (snd smaller)
    where
    smaller = position-sound bound offset k q

bound : (c : P.Classifier) (q : Nat) (package : Q.Package C.empty)
  → Q.at c q ≡ just package → q ≤ P.arity c
bound c q package p = step (P.position (suc (P.arity c)) q) refl p
  where
  step : (m : Maybe (Fin (suc (P.arity c)))) → P.position (suc (P.arity c)) q ≡ m
    → P.choose m (λ e → just (Q.partial c e)) ≡ just package → q ≤ P.arity c
  step nothing e p = rec (¬nothing≡just p)
  step (just j) e p = pred-≤-pred (snd (position-sound (suc (P.arity c)) q j e))

next : (c : P.Classifier) (q : Nat) (package : Q.Package C.empty)
  → Q.at c (suc q) ≡ just package
  → Σ (Fin (P.arity c)) (λ j →
      (P.position (P.arity c) q ≡ just j) ×
      (St.index j ≡ q) × (Q.partial c (fsuc j) ≡ package))
next c q package p = step (P.position (P.arity c) q) refl p
  where
  Result = Σ (Fin (P.arity c)) (λ j → (P.position (P.arity c) q ≡ just j) ×
    (St.index j ≡ q) × (Q.partial c (fsuc j) ≡ package))
  step : (m : Maybe (Fin (P.arity c))) → P.position (P.arity c) q ≡ m
    → P.choose (St.map-maybe fsuc m) (λ e → just (Q.partial c e)) ≡ just package → Result
  step nothing e p = rec (¬nothing≡just p)
  step (just j) e p = j , e , fst (position-sound (P.arity c) q j e) , just-inj _ _ p

position-index : ∀ {n} (j : Fin n) → P.position n (St.index j) ≡ just j
position-index {zero} ()
position-index {suc n} j = St.fin-cases
  (λ j → P.position (suc n) (St.index j) ≡ just j) j refl
  (λ q → cong (St.map-maybe fsuc) (position-index q))

indexed-at : (c : P.Classifier) (e : Fin (suc (P.arity c)))
  → Q.at c (St.index e) ≡ just (Q.partial c e)
indexed-at c e = cong (λ m → P.choose m (λ q → just (Q.partial c q))) (position-index e)
