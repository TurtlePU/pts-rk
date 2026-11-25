{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryExpansionTypeUniqueness where

-- Derived certificate operations through the proved original-typing bridge.
-- Confluence and forward subject reduction supply a common typed reduct;
-- no backwards typing or source-equivalence premise is used.
open import PTSPrelude
import BoundedReduction as R
import CombinatoryExpansionTyping as E
import CombinatoryExpansionTypingNative as Native
import NativePreservation as Preservation
import NativeConfluence as Confluence
private variable n : Nat

type-stability : {Γ : E.Context n} {t u A B : E.Shape n}
  → E.WellFormed Γ → E.Typing Γ t A → E.Typing Γ u B
  → E.Equal t u → E.Equal A B
type-stability wf p q e = Native.quote-equality
  (Preservation.type-stability (Native.sound-wf wf)
    (Native.sound p) (Native.sound q) (Native.sound-equality e))

rank-stability : {Γ : E.Context n} {A B : E.Shape n} {a b : Nat}
  → E.WellFormed Γ → E.Typing Γ A (R.U a) → E.Typing Γ B (R.U b)
  → E.Equal A B → a ≡ b
rank-stability wf p q e = Confluence.sort-injective
  (Native.sound-equality (type-stability wf p q e))
