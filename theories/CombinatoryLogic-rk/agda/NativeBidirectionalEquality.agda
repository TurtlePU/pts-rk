{-# OPTIONS --cubical --safe --guardedness #-}
module NativeBidirectionalEquality where

-- An equality law contains TWO actual original PTS proofs. Symmetry swaps
-- them; no same-predicate-rank Leibniz symmetry or extensionality is assumed.
-- This is the fixed-rank result relation for law-bearing Church handlers,
-- not equality of Church function inhabitants themselves.
open import PTSPrelude
open import Cubical.Data.Nat.Order using (≤-trans)
import NativeTyping as N
import BoundedReduction as Raw
import NativeLeibniz as L
import NativeLeibnizSymmetry as S
import NativeLeibnizCongruence as C
import NativeLeibnizLowering as Lower
import NativeRanks as Ranks
private variable n a b : Nat

record Proof (Γ : N.Context n) (k : Nat) (A x y : N.Term n) : Set where
  constructor bidirectional
  field
    forward backward : N.Term n
    forward-typed : N.Typ Γ forward (L.equality k A x y)
    backward-typed : N.Typ Γ backward (L.equality k A y x)
open Proof public

reflexivity : {Γ : N.Context n} {A x : N.Term n} (k : Nat)
  → N.Typ Γ A (Raw.U a) → N.Typ Γ x A → Proof Γ k A x x
reflexivity {A = A} {x} k hA hx = bidirectional
  (L.reflexivity k A x) (L.reflexivity k A x)
  (L.reflexivity-typed k hA hx) (L.reflexivity-typed k hA hx)

reverse : {Γ : N.Context n} {k : Nat} {A x y : N.Term n}
  → Proof Γ k A x y → Proof Γ k A y x
reverse (bidirectional e d he hd) = bidirectional d e hd he

compose : {Γ : N.Context n} {A x y z : N.Term n} (k : Nat)
  → N.Typ Γ A (Raw.U a) → N.Typ Γ x A → N.Typ Γ z A
  → Proof Γ k A x y → Proof Γ k A y z → Proof Γ k A x z
compose {A = A} {x} {z = z} k hA hx hz p q = bidirectional
  (L.transitivity k A x (forward p) (forward q))
  (L.transitivity k A z (backward q) (backward p))
  (L.transitivity-typed k hA hx (forward-typed p) (forward-typed q))
  (L.transitivity-typed k hA hz (backward-typed q) (backward-typed p))

congruence : {Γ : N.Context n} {A B f x y : N.Term n} (k : Nat)
  → N.Typ Γ A (Raw.U a) → N.Typ Γ B (Raw.U b)
  → N.Typ Γ f (L.arrow A B) → N.Typ Γ x A → N.Typ Γ y A
  → Proof Γ k A x y → Proof Γ k B (Raw.app f x) (Raw.app f y)
congruence {A = A} {B} {f} k hA hB hf hx hy p = bidirectional
  (C.congruence k A B f (forward p)) (C.congruence k A B f (backward p))
  (C.congruence-typed k hA hB hf hx hy (forward-typed p))
  (C.congruence-typed k hA hB hf hy hx (backward-typed p))

-- A primitive handler law may alternatively be supplied ONCE at the higher
-- predicate level. Subsequent equality derivations stay at k regardless of
-- their depth: lowering constructs the forward field, symmetry the reverse.
from-raised : {Γ : N.Context n} {A x y e : N.Term n} (k : Nat)
  → N.Typ Γ A (Raw.U a) → N.Typ Γ x A → N.Typ Γ y A
  → N.Typ Γ e (L.equality (L.equality-rank a k) A x y)
  → Proof Γ k A x y
from-raised {a = a} {A = A} {x} {e = e} k hA hx hy he = bidirectional
  (Lower.lower-to (L.equality-rank a k) k A x e) (S.symmetry k A x e)
  (Lower.lower-to-typed (L.equality-rank a k) k
    (≤-trans (Ranks.max-right (suc k) k)
      (Ranks.max-right (suc (L.predicate-rank a)) (max (suc k) k))) hA hx hy he)
  (S.symmetry-typed k hA hx hy he)

reverse-involutive : {Γ : N.Context n} {k : Nat} {A x y : N.Term n}
  (p : Proof Γ k A x y) → reverse (reverse p) ≡ p
reverse-involutive p = refl
