{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryChurchPayload where

-- Concrete unary output size from ORIGINAL annotated Church input nodes.
-- All rank/universe/index/catalogue payloads and all four children count.
-- This is an encoding-length theorem, not a machine runtime theorem.
open import PTSPrelude
open import Cubical.Data.Nat using (_+_; _·_; _^_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List using (length)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import SKSource as L
import SKSourceEquality as View
import CombinatoryChurchEncoding as C
import CombinatoryChurchSurface as Surface
import CombinatoryChurchEncodingSound as Sound
import CombinatoryChurchHeights as Height
import CombinatoryChurchLevels as Levels
import CombinatoryCodeHeight as H
import CombinatoryCodePayload as Payload
import CombinatoryCodeSerialization as Serialization
import CombinatoryFullMeasure as Full
import BoundedReduction as Native
import FiniteBounds as Bound

bound : Nat → Nat
bound n = (72 + n · 40) · 5 ^ (4 + (8 ^ suc n) · 5)

private
  factor : (n : Nat) → Payload.node-bound (suc n · 10) zero ≡ 72 + n · 40
  factor n = solveℕ!
  exponent : (p : Nat) → suc (H.compiler-bound zero p) ≡ 4 + p · 5
  exponent p = solveℕ!

output-size : ∀ {D} {t : L.Source L.ε D} → C.Pure t
  → Payload.size (Surface.close (View.forget t)) ≤ bound (Native.nodes (Sound.erase t))
output-size {t = t} pure =
  subst (Payload.size (Surface.close (View.forget t)) ≤_)
    (cong₂ _·_ (factor n) (cong (5 ^_) (exponent (8 ^ suc n))))
    (≤-trans (Payload.size-bound (Surface.close (View.forget t)) (Levels.surface-levels pure))
      (Bound.product-monotone {a = Payload.node-bound (suc n · 10) zero}
        {b = Payload.node-bound (suc n · 10) zero} ≤-refl (Height.source-size t)))
  where n = Native.nodes (Sound.erase t)

bound-monotone : ∀ {m n} → m ≤ n → bound m ≤ bound n
bound-monotone {m} {n} p = Bound.product-monotone
  {a = 72 + m · 40} {b = 72 + n · 40}
  {c = 5 ^ (4 + (8 ^ suc m) · 5)} {e = 5 ^ (4 + (8 ^ suc n) · 5)}
  (≤-k+ {k = 72} (≤-·k {k = 40} p))
  (Bound.power-exponent-monotone 5
    {m = 4 + (8 ^ suc m) · 5} {n = 4 + (8 ^ suc n) · 5} (4 , refl)
    (≤-k+ {k = 4} (≤-·k {k = 5}
      (Bound.power-exponent-monotone 8 {m = suc m} {n = suc n} (7 , refl) (suc-≤-suc p)))))

-- Any larger input measure, including the documented unary serialization
-- of original Church syntax, can instantiate this explicit premise.
output-size-at : ∀ {D n} {t : L.Source L.ε D} → C.Pure t
  → Native.nodes (Sound.erase t) ≤ n
  → Payload.size (Surface.close (View.forget t)) ≤ bound n
output-size-at pure p = ≤-trans (output-size pure) (bound-monotone p)

serialized-output-size : ∀ {D} {t : L.Source L.ε D} → C.Pure t
  → length (Serialization.serialize (Surface.close (View.forget t)))
    ≤ bound (Native.nodes (Sound.erase t))
serialized-output-size {t = t} pure =
  subst (λ k → k ≤ bound (Native.nodes (Sound.erase t)))
    (sym (Serialization.serialized-length (Surface.close (View.forget t)))) (output-size pure)

serialized-output-size-at : ∀ {D n} {t : L.Source L.ε D} → C.Pure t
  → Native.nodes (Sound.erase t) ≤ n
  → length (Serialization.serialize (Surface.close (View.forget t))) ≤ bound n
serialized-output-size-at pure p = ≤-trans (serialized-output-size pure) (bound-monotone p)
