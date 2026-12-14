{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCodeSize where

-- Bound the established full four-child node count by structural height.
-- This counts metadata nodes, but not unary/binary numeral payloads.
open import PTSPrelude
open import Cubical.Data.Nat using (_+_; _·_; _^_)
open import Cubical.Data.Nat.Order
open import Cubical.Tactics.NatSolver using (solveℕ!)
import CombinatoryAnnotatedCode as A
import CombinatoryFullMeasure as Full
import CombinatoryCodeHeight as H
import CombinatoryAnnotatedBracket as C
import FiniteBounds as Bound
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

private
  positive : (d : Nat) → 1 ≤ 5 ^ d
  positive zero = ≤-refl
  positive (suc d) = Bound.product-monotone {a = 1} {b = 5} {c = 1} {e = 5 ^ d} (4 , refl) (positive d)

  five-sum : (b : Nat) → b + (b + (b + (b + b))) ≡ 5 · b
  five-sum b = solveℕ!

size-height : (t : T.Code n) → Full.size t ≤ 5 ^ suc (H.height t)
size-height (T.universe i) = 4 , refl
size-height (T.atom h) = 4 , refl
size-height (T.var i) = 4 , refl
size-height (T.application a b D E f x) = subst (Full.size (T.application a b D E f x) ≤_) (five-sum B)
  (≤-+-≤ (positive (suc M))
    (≤-+-≤ (raise D (H.max-left (H.height D) M₃))
      (≤-+-≤ (raise E (≤-trans (H.max-left (H.height E) M₂) (H.max-right (H.height D) M₃)))
        (≤-+-≤ (raise f (≤-trans (H.max-left (H.height f) (H.height x))
            (≤-trans (H.max-right (H.height E) M₂) (H.max-right (H.height D) M₃))))
          (raise x (≤-trans (H.max-right (H.height f) (H.height x))
            (≤-trans (H.max-right (H.height E) M₂) (H.max-right (H.height D) M₃))))))))
  where
  M₂ = max (H.height f) (H.height x)
  M₃ = max (H.height E) M₂
  M = max (H.height D) M₃
  B = 5 ^ suc M
  raise : (t : T.Code n) → H.height t ≤ M → Full.size t ≤ B
  raise t p = ≤-trans (size-height t) (Bound.power-exponent-monotone 5 (4 , refl) (suc-≤-suc p))

compile-size : {h : Nat} (Γ : C.Context n) (a : Nat) (D : T.Code n) (body : T.Code (suc n))
  → H.height D ≤ h → (∀ i → H.height (snd (Γ i)) ≤ h)
  → Full.size (C.compile-fixed Γ a D body) ≤ 5 ^ suc (H.compiler-bound h (H.height body))
compile-size Γ a D body hD hΓ = ≤-trans (size-height (C.compile-fixed Γ a D body))
  (Bound.power-exponent-monotone 5 (4 , refl) (suc-≤-suc (H.compile-fixed-height Γ a D body hD hΓ)))
