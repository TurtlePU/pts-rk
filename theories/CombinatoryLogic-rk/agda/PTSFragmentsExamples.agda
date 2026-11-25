{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentsExamples where

-- Erased grade witnesses preserve the whole-value computation of goal 2.
open import PTSPrelude
open import Cubical.Data.Nat.Order using (≤-refl; ≤-sucℕ)
import CumulativeRestriction as R
import PTSNormal as P
import PTSFragments as F
import CombinatoryCheckedTraversalExamples as Input

closed : F.Tm (F.empty {g = 5})
closed = R.bounded (P.normalize P.ε Input.input Input.coherent) ≤-refl

other-history : F.Tm (F.empty {g = 5})
other-history = R.bounded (P.normalize P.ε Input.input Input.other-history) ≤-refl

expected : F.Tm (F.empty {g = 5})
expected = R.bounded (P.univ 3) ≤-refl

closed-beta : closed ≡ expected
closed-beta = refl

closed-beta-other-history : other-history ≡ expected
closed-beta-other-history = refl

larger : F.Tm (F.empty {g = 6})
larger = R.bounded (P.univ 3) ≤-sucℕ

included-whole-value : F.includeTm {Γ = F.empty {g = 5}} ≤-sucℕ closed ≡ larger
included-whole-value = refl

inferred-type : P.tyOf (F.readTm {Γ = F.empty {g = 5}} closed) ≡ (zero , P.U zero)
inferred-type = refl
