{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryBoundedReification where

-- Recover actual finite substitution certificates from bounded validity.
-- The whole dependency cone is independent expansion syntax and its six
-- rules; native typing/Readout/normalization are not used.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import BoundedReduction as R
import CombinatoryExpansionTyping as E
import CombinatoryExpansionSubstitutions as Finite
import CombinatoryRawExpansionData as Raw
import CombinatoryRawAnnotatedData as A
import CombinatoryRawDelayedData as Lists
import CombinatoryBoundedContexts as B
private variable n : Nat

Tail : Nat → Raw.Environment n → Set
Tail zero ν = ∀ i → ν i ≡ R.U zero
Tail (suc k) ν = Tail k (λ i → ν (suc i))
tail : (c : B.Context) (Γ : E.Context n) (ν : Raw.Environment n) → B.Valid Γ ν c → Tail (B.scope c) ν
tail B.empty Γ ν v = v
tail (B.extend c r A) Γ ν (v , p) = tail c Γ (λ i → ν (suc i)) v

restrict : (k : Nat) → Raw.Environment n → Fin k → E.Shape n
restrict k ν i = ν (St.index i)
canonical-image : (k : Nat) (ν : Raw.Environment n) → Tail k ν → (i : Nat)
  → R.replace (restrict k ν) (Raw.canonical k i) ≡ ν i
canonical-image zero ν h i = sym (h i)
canonical-image (suc k) ν h zero = refl
canonical-image (suc k) ν h (suc i) = Finite.replace-rename fsuc (restrict (suc k) ν) (Raw.canonical k i)
  ∙ canonical-image k (λ j → ν (suc j)) h i
read-canonical : (k : Nat) (ν : Raw.Environment n) → Tail k ν → (t : Raw.Term)
  → R.replace (restrict k ν) (Raw.read (Raw.canonical k) t) ≡ Raw.read ν t
read-canonical k ν h t = Raw.read-replace (restrict k ν) (Raw.canonical k) t
  ∙ Raw.read-cong _ ν (canonical-image k ν h) t

lookup : (c : B.Context) (Γ : E.Context n) (ν : Raw.Environment n) → B.Valid Γ ν c
  → Finite.Pointwise Γ (B.under c) (restrict (B.scope c) ν)
lookup B.empty Γ ν v ()
lookup (B.extend c r A) Γ ν (v , p) i = St.fin-cases
  (λ i → E.Typing Γ (restrict (suc (B.scope c)) ν i)
    (R.replace (restrict (suc (B.scope c)) ν) (E.lookup (B.under (B.extend c r A)) i))) i
  (subst (E.Typing Γ (ν zero))
    (sym (Finite.replace-rename fsuc (restrict (suc (B.scope c)) ν) (Raw.read (Raw.canonical (B.scope c)) A)
      ∙ read-canonical (B.scope c) (λ j → ν (suc j)) (tail c Γ (λ j → ν (suc j)) v) A)) p)
  (λ j → subst (E.Typing Γ (ν (suc (St.index j))))
    (sym (Finite.replace-rename fsuc (restrict (suc (B.scope c)) ν) (E.lookup (B.under c) j)))
    (lookup c Γ (λ k → ν (suc k)) v j))

realize-valid : (c : B.Context) (Γ : E.Context n) (ν : Raw.Environment n) → B.Valid Γ ν c
  → E.Substitution Γ (B.under c) (Finite.images (B.scope c) (restrict (B.scope c) ν))
realize-valid c Γ ν v = Finite.certify (B.under c) (restrict (B.scope c) ν) (lookup c Γ ν v)

realize-sub : (c d : B.Context) (ss : A.Terms) → B.Sub c d (Lists.at ss)
  → E.Substitution (B.under c) (B.under d)
      (Finite.images (B.scope d)
        (λ i → Raw.read (Raw.canonical (B.scope c)) (Lists.at ss (St.index i))))
realize-sub c d ss h = realize-valid d (B.under c)
  (λ i → Raw.read (Raw.canonical (B.scope c)) (Lists.at ss i))
  (h (B.under c) (Raw.canonical (B.scope c)) (B.canonical-valid c))
