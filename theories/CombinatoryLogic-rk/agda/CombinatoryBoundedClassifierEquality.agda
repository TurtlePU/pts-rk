{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryBoundedClassifierEquality where

-- Classifier equality is first derived in the actual well-formed canonical
-- context, then reindexed as an independent equality certificate. We do not
-- assume the arbitrary ambient testing context is well formed.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
import BoundedReduction as R
import CombinatoryExpansionTyping as E
import CombinatoryExpansionActions as Action
import CombinatoryExpansionTypeUniqueness as Unique
import CombinatoryRawExpansionData as Raw
import CombinatoryBoundedContexts as B
private variable n : Nat

open import CombinatoryBoundedReification public
  using (Tail; tail; restrict; canonical-image; read-canonical)

classifier-equal : (c : B.Context) (t u A C : Raw.Term)
  → B.Good c → B.Typed c t A → B.Typed c u C → B.Equal c t u → B.Equal c A C
classifier-equal c t u A C g p q e Γ ν v = subst2 E.Equal
  (read-canonical (B.scope c) ν (tail c Γ ν v) A)
  (read-canonical (B.scope c) ν (tail c Γ ν v) C)
  (Action.equality-replace (restrict (B.scope c) ν)
    (Unique.type-stability (B.wellformed c g)
      (p (B.under c) (Raw.canonical (B.scope c)) (B.canonical-valid c))
      (q (B.under c) (Raw.canonical (B.scope c)) (B.canonical-valid c))
      (e (B.under c) (Raw.canonical (B.scope c)) (B.canonical-valid c))))
