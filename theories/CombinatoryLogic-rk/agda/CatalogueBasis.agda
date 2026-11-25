{-# OPTIONS --cubical --safe --guardedness #-}
module CatalogueBasis where

-- A finite family of fixed closed schemes. Indices are only natural ranks;
-- no arbitrary term, type, derivation or requested result enters this table.
open import PTSPrelude

data Atom : Set where
  K P : Nat → Nat → Atom
  S : Nat → Nat → Nat → Atom
  I1 : Nat → Atom
  I6 I7 : Nat → Nat → Atom
  P3 : Nat → Nat → Nat → Atom

private
  tailRank : Nat → Nat → Nat → Nat
  tailRank a b c = max (suc (max (suc a) (max (suc b) c)))
    (max (suc (max (suc a) b)) (max (suc a) c))

rank : Atom → Nat
rank (K a b) = max 1 (max 1 (max (suc a) (max (suc b) a)))
rank (P a b) = suc (suc a)
rank (S a b c) = max 1 (max (suc (suc a))
  (max (suc (max (suc a) (suc b))) (tailRank a b c)))
rank (I1 a) = max 1 (max (suc a) a)
rank (I6 a b) = 1
rank (I7 a b) = suc a
rank (P3 a b c) = 1
