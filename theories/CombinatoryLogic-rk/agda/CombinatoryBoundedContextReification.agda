{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryBoundedContextReification where

-- Canonical ranked contexts and heterogeneous equality recovered from the
-- bounded universal model, using only independent expansion certificates.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J; substRefl)
import BoundedReduction as Raw
import CombinatoryExpansionTyping as E
import CombinatoryRankedExpansionContexts as Rank
import CombinatoryRawExpansionData as R
import CombinatoryBoundedContexts as B

ranked : (c : B.Context) → Rank.Context (B.scope c)
ranked B.empty = Rank.empty
ranked (B.extend c r A) = Rank.extend (ranked c) r (R.read (R.canonical (B.scope c)) A)

erase-ranked : (c : B.Context) → Rank.erase (ranked c) ≡ B.under c
erase-ranked B.empty = refl
erase-ranked (B.extend c r A) = cong (λ Γ → E.extend Γ (R.read (R.canonical (B.scope c)) A)) (erase-ranked c)

sorted : (c : B.Context) (r : Nat) (A : R.Term) → B.Sorted c r A
  → E.Typing (Rank.erase (ranked c)) (R.read (R.canonical (B.scope c)) A) (Raw.U r)
sorted c r A p = subst (λ Γ → E.Typing Γ (R.read (R.canonical (B.scope c)) A) (Raw.U r))
  (sym (erase-ranked c)) (p (B.under c) (R.canonical (B.scope c)) (B.canonical-valid c))

good : ∀ {c} → B.Good c → Rank.Good (ranked c)
good {B.empty} g = Rank.empty
good {B.extend c r A} (g , p) = Rank.extend (good {c} g) (sorted c r A p)

record ScopeEq (c d : B.Context) : Set where
  constructor scope-equality
  field
    scope : B.scope c ≡ B.scope d
    related : Rank.Equal (subst Rank.Context scope (ranked c)) (ranked d)

extend-equal : ∀ {n m} (Γ : Rank.Context n) (A B : R.Term) (r : Nat)
  → E.Typing (Rank.erase Γ) (R.read (R.canonical n) A) (Raw.U r)
  → E.Equal (R.read (R.canonical n) A) (R.read (R.canonical n) B)
  → (p : n ≡ m) (Δ : Rank.Context m)
  → Rank.Equal (subst Rank.Context p Γ) Δ
  → E.Typing (Rank.erase Δ) (R.read (R.canonical m) B) (Raw.U r)
  → Rank.Equal (subst Rank.Context (cong suc p) (Rank.extend Γ r (R.read (R.canonical n) A)))
      (Rank.extend Δ r (R.read (R.canonical m) B))
extend-equal {n} Γ A B r hA eq p = J
  (λ m p → (Δ : Rank.Context m) → Rank.Equal (subst Rank.Context p Γ) Δ
    → E.Typing (Rank.erase Δ) (R.read (R.canonical m) B) (Raw.U r)
    → Rank.Equal (subst Rank.Context (cong suc p) (Rank.extend Γ r (R.read (R.canonical n) A)))
        (Rank.extend Δ r (R.read (R.canonical m) B)))
  (λ Δ h hB → subst (λ Θ → Rank.Equal Θ (Rank.extend Δ r (R.read (R.canonical n) B)))
    (sym (substRefl {B = Rank.Context} (Rank.extend Γ r (R.read (R.canonical n) A))))
    (Rank.extend (subst (λ Θ → Rank.Equal Θ Δ) (substRefl {B = Rank.Context} Γ) h) hA hB eq)) p

from-declarations : ∀ {c d} → B.Good c → B.Good d → B.Declarations c d → ScopeEq c d
from-declarations gc gd B.empty = scope-equality refl
  (subst (λ Γ → Rank.Equal Γ Rank.empty) (sym (substRefl {B = Rank.Context} Rank.empty)) Rank.empty)
from-declarations {c = B.extend c r A} {d = B.extend d .r B} (gc , hA) (gd , hB) (B.extend e eq) =
  let old = from-declarations gc gd e
      p = ScopeEq.scope old
  in scope-equality (cong suc p)
    (extend-equal (ranked c) A B r (sorted c r A hA)
      (eq (B.under c) (R.canonical (B.scope c)) (B.canonical-valid c)) p (ranked d)
      (ScopeEq.related old) (sorted d r B hB))

context-equality : ∀ {c d} → B.ContextEq c d → ScopeEq c d
context-equality e = from-declarations (B.ContextEq.left e) (B.ContextEq.right e) (B.ContextEq.declarations e)
