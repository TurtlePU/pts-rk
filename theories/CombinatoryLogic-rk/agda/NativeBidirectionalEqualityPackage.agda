{-# OPTIONS --cubical --safe --guardedness #-}
module NativeBidirectionalEqualityPackage where

-- The bidirectional law is an ACTUAL Church pair inside original PTS-rk.
-- Its two projections compute by beta. No eta law for arbitrary packages is
-- asserted, and this is still equality of handler results, not Church codes.
open import PTSPrelude
import NativeTyping as N
import BoundedReduction as R
import NativeLeibniz as L
import NativeChurchPair as Pair
import NativeBidirectionalEquality as E
private variable n a : Nat

equality : Nat → Nat → N.Term n → N.Term n → N.Term n → N.Term n
equality a k A x y = Pair.pair-type (L.equality-rank a k)
  (L.equality k A x y) (L.equality k A y x)
rank : Nat → Nat → Nat
rank a k = Pair.pair-rank (L.equality-rank a k) (L.equality-rank a k) (L.equality-rank a k)

pack : Nat → Nat → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n
pack a k A x y e d = Pair.pair (L.equality-rank a k) (L.equality k A x y) (L.equality k A y x) e d
forward backward : Nat → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n
forward k A x y p = Pair.eliminate p (L.equality k A x y)
  (Pair.select-left (L.equality k A x y) (L.equality k A y x))
backward k A x y p = Pair.eliminate p (L.equality k A y x)
  (Pair.select-right (L.equality k A x y) (L.equality k A y x))

sorted : {Γ : N.Context n} {A x y : N.Term n} (k : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ x A → N.Typ Γ y A
  → N.Typ Γ (equality a k A x y) (R.U (rank a k))
sorted {a = a} k hA hx hy = Pair.pair-sorted (L.equality-rank a k)
  (L.equality-sorted k hA hx hy) (L.equality-sorted k hA hy hx)

pack-typed : {Γ : N.Context n} {A x y : N.Term n} (k : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ x A → N.Typ Γ y A
  → (p : E.Proof Γ k A x y)
  → N.Typ Γ (pack a k A x y (E.forward p) (E.backward p)) (equality a k A x y)
pack-typed {a = a} k hA hx hy p = Pair.pair-typed (L.equality-rank a k)
  (L.equality-sorted k hA hx hy) (L.equality-sorted k hA hy hx)
  (E.forward-typed p) (E.backward-typed p)

unpack : {Γ : N.Context n} {A x y p : N.Term n} (k : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ x A → N.Typ Γ y A
  → N.Typ Γ p (equality a k A x y) → E.Proof Γ k A x y
unpack {a = a} {A = A} {x} {y} {p} k hA hx hy hp = E.bidirectional
  (forward k A x y p) (backward k A x y p)
  (Pair.eliminate-typed {A = L.equality k A x y} {B = L.equality k A y x} {p = p} (L.equality-rank a k) hp (L.equality-sorted k hA hx hy)
    (Pair.select-left-typed {A = L.equality k A x y} {B = L.equality k A y x} (L.equality-sorted k hA hx hy) (L.equality-sorted k hA hy hx)))
  (Pair.eliminate-typed {A = L.equality k A x y} {B = L.equality k A y x} {p = p} (L.equality-rank a k) hp (L.equality-sorted k hA hy hx)
    (Pair.select-right-typed {A = L.equality k A x y} {B = L.equality k A y x} (L.equality-sorted k hA hx hy) (L.equality-sorted k hA hy hx)))

forward-beta : (a k : Nat) (A x y e d : N.Term n)
  → R.Steps (forward k A x y (pack a k A x y e d)) e
forward-beta a k A x y e d = R.steps-trans
  (Pair.eliminate-beta (L.equality-rank a k) (L.equality k A x y) (L.equality k A y x) e d
    (L.equality k A x y) (Pair.select-left (L.equality k A x y) (L.equality k A y x)))
  (Pair.select-left-beta (L.equality k A x y) (L.equality k A y x) e d)
backward-beta : (a k : Nat) (A x y e d : N.Term n)
  → R.Steps (backward k A x y (pack a k A x y e d)) d
backward-beta a k A x y e d = R.steps-trans
  (Pair.eliminate-beta (L.equality-rank a k) (L.equality k A x y) (L.equality k A y x) e d
    (L.equality k A y x) (Pair.select-right (L.equality k A x y) (L.equality k A y x)))
  (Pair.select-right-beta (L.equality k A x y) (L.equality k A y x) e d)

reflexivity : (a k : Nat) → N.Term n → N.Term n → N.Term n
reflexivity a k A x = pack a k A x x (L.reflexivity k A x) (L.reflexivity k A x)
reverse : (a k : Nat) → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n
reverse a k A x y p = pack a k A y x (backward k A x y p) (forward k A x y p)
compose : (a k : Nat) → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n
compose a k A x y z p q = pack a k A x z
  (L.transitivity k A x (forward k A x y p) (forward k A y z q))
  (L.transitivity k A z (backward k A y z q) (backward k A x y p))

reflexivity-typed : {Γ : N.Context n} {A x : N.Term n} (k : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ x A
  → N.Typ Γ (reflexivity a k A x) (equality a k A x x)
reflexivity-typed k hA hx = pack-typed k hA hx hx (E.reflexivity k hA hx)
reverse-typed : {Γ : N.Context n} {A x y p : N.Term n} (k : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ x A → N.Typ Γ y A
  → N.Typ Γ p (equality a k A x y)
  → N.Typ Γ (reverse a k A x y p) (equality a k A y x)
reverse-typed k hA hx hy hp = pack-typed k hA hy hx (E.reverse (unpack k hA hx hy hp))
compose-typed : {Γ : N.Context n} {A x y z p q : N.Term n} (k : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ x A → N.Typ Γ y A → N.Typ Γ z A
  → N.Typ Γ p (equality a k A x y) → N.Typ Γ q (equality a k A y z)
  → N.Typ Γ (compose a k A x y z p q) (equality a k A x z)
compose-typed k hA hx hy hz hp hq = pack-typed k hA hx hz
  (E.compose k hA hx hz (unpack k hA hx hy hp) (unpack k hA hy hz hq))

import NativeLeibnizCongruence as Congruence

congruence : (b k : Nat) → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n
congruence b k A B f x y p = pack b k B (R.app f x) (R.app f y)
  (Congruence.congruence k A B f (forward k A x y p))
  (Congruence.congruence k A B f (backward k A x y p))
congruence-typed : ∀ {b} {Γ : N.Context n} {A B f x y p : N.Term n} (k : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ B (R.U b) → N.Typ Γ f (L.arrow A B)
  → N.Typ Γ x A → N.Typ Γ y A → N.Typ Γ p (equality a k A x y)
  → N.Typ Γ (congruence b k A B f x y p) (equality b k B (R.app f x) (R.app f y))
congruence-typed k hA hB hf hx hy hp = pack-typed k hB (L.arrow-apply hf hx) (L.arrow-apply hf hy)
  (E.congruence k hA hB hf hx hy (unpack k hA hx hy hp))
