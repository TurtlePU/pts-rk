{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchRanks where

-- Exact scalar simplification of the existing predicative Church interfaces.
-- These are equalities of original rank calculations, not cumulativity.
open import PTSPrelude
import NativeChurchTree as Tree
import NativeChurchPair as Pair
import NativeChurchTreeView as View

raise2 raise4 raise6 : Nat → Nat
raise2 r = suc (suc r)
raise4 r = raise2 (raise2 r)
raise6 r = raise2 (raise4 r)

private
  max-same : (r : Nat) → max r r ≡ r
  max-same zero = refl
  max-same (suc r) = cong suc (max-same r)
  max-next : (r : Nat) → max (suc r) r ≡ suc r
  max-next zero = refl
  max-next (suc r) = cong suc (max-next r)
  max-prev : (r : Nat) → max r (suc r) ≡ suc r
  max-prev zero = refl
  max-prev (suc r) = cong suc (max-prev r)
  max-two : (r : Nat) → max (raise2 r) r ≡ raise2 r
  max-two zero = refl
  max-two (suc r) = cong suc (max-two r)

branch : (r : Nat) → Tree.branch-rank r ≡ suc r
branch r = cong (max (suc r)) (max-next r) ∙ max-same (suc r)
tree : (r : Nat) → Tree.code-rank r ≡ raise2 r
tree r = cong (λ b → max 1 (max (suc r) (max (suc b) r))) (branch r)
  ∙ cong (λ x → max 1 (max (suc r) x)) (max-two r)
  ∙ cong (max 1) (cong suc (max-prev r))
pair : (r : Nat) → Pair.pair-rank r r r ≡ raise2 r
pair r = cong (λ b → max 1 (max (suc b) r)) (branch r)
  ∙ cong (max 1) (max-two r)
half : (r : Nat) → View.half-rank r ≡ raise4 r
half r = cong (λ a → Pair.pair-rank a a a) (tree r) ∙ pair (raise2 r)
view : (r : Nat) → View.input-rank r ≡ raise6 r
view r = cong (λ a → Pair.pair-rank a a a) (half r) ∙ pair (raise4 r)
