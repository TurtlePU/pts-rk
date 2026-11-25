{-# OPTIONS --cubical --safe --guardedness #-}
module CumulativeRestriction where

-- Cumulative subtypes retain their underlying computational data. The bound
-- is irrelevant, preserving whole-value definitional computation. Relevant
-- bounds needed by finite encoders are recovered by a decidable comparison.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (_∧_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-trans; ≤Dec)
open import Cubical.Relation.Nullary using (yes; no)
open import IrrelevantDiscreteEquality using (irrelevant-empty)

record Bounded {A : Set} (weight : A → Nat) (g : Nat) : Set where
  constructor bounded
  field
    value : A
    .fits : weight value ≤ g
open Bounded public using (value)

bound : {A : Set} {weight : A → Nat} {g : Nat} (x : Bounded weight g)
  → weight (value x) ≤ g
bound {weight = weight} {g} (bounded x p) with ≤Dec (weight x) g
... | yes q = q
... | no np = irrelevant-empty (np p)

module Restrict {A : Set} (weight : A → Nat) where
  Carrier : Nat → Set
  Carrier = Bounded weight

  read : {g : Nat} → Carrier g → A
  read = value

  include : {g h : Nat} → g ≤ h → Carrier g → Carrier h
  include p (bounded x q) = bounded x (≤-trans q p)

  include-read : {g h : Nat} (p : g ≤ h) (x : Carrier g)
    → read (include p x) ≡ read x
  include-read p x = refl

  include-identity : {g : Nat} (x : Carrier g) → include ≤-refl x ≡ x
  include-identity x = refl

  include-compose : {g h k : Nat} (p : g ≤ h) (q : h ≤ k) (x : Carrier g)
    → include q (include p x) ≡ include (≤-trans p q) x
  include-compose p q x = refl

  read-injective : {g : Nat} {x y : Carrier g} → read x ≡ read y → x ≡ y
  read-injective {g} {bounded x px} {bounded y py} e i = bounded (e i)
    (subst (λ z → weight z ≤ g) (λ j → e (i ∧ j)) px)

  include-injective : {g h : Nat} (p : g ≤ h) {x y : Carrier g}
    → include p x ≡ include p y → x ≡ y
  include-injective p e = read-injective (cong value e)

  cover : (x : A) → Carrier (weight x)
  cover x = bounded x ≤-refl

  cover-read : (x : A) → read (cover x) ≡ x
  cover-read x = refl

  history : {g : Nat} (x : A) .(p q : weight x ≤ g)
    → bounded {weight = weight} {g = g} x p ≡ bounded x q
  history x p q = refl
