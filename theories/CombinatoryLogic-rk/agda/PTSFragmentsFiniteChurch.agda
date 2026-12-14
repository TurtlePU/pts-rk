{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentsFiniteChurch where

-- Native finite codes for the remaining two dependent sorts. These codes
-- represent actual contexts/substitutions faithfully; they are not a claim
-- that contexts themselves inhabit a common original PTS type.
open import PTSPrelude
open import Cubical.Data.Nat.Order using (_≤_)
import PTSFragments as F
import PTSFragmentContexts as Contexts
import PTSFragmentSubstitutions as Substitutions
import FiniteSubtypeEnumeration as Enum
import NativeFiniteEnumeratedTables as Tables
import NativeChurchChoice as Choice
import NativeTyping as Native

module Encoding {A : Set} (enumeration : Enum.Enumeration A) (data-rank : Nat) where
  cardinality : Nat
  cardinality = Enum.cardinality enumeration
  code : {n : Nat} → A → Native.Term n
  code = Tables.code data-rank enumeration
  typed : {n : Nat} (Δ : Native.Context n) (x : A)
    → Native.Typ Δ (code x) (Choice.choice data-rank cardinality)
  typed Δ = Tables.code-typed Δ data-rank enumeration
  faithful : {n : Nat} (x y : A)
    → Native.Beta (code {n = n} x) (code y) → x ≡ y
  faithful = Tables.code-beta-injective data-rank enumeration
  reflect : {n : Nat} {x y : A}
    → x ≡ y → Native.Beta (code {n = n} x) (code y)
  reflect = Tables.code-beta-reflect data-rank enumeration

module Context (g data-rank : Nat) =
  Encoding (Contexts.At.enumeration g) data-rank

module Substitution {g : Nat} (Γ Δ : F.Con g) (data-rank : Nat) =
  Encoding (Substitutions.At.enumeration Γ Δ) data-rank

module ContextInclusion {g h : Nat} (p : g ≤ h) (data-rank : Nat) =
  Tables.Unary data-rank (Contexts.At.enumeration g) (Contexts.At.enumeration h)
    (F.includeCon p)

module SubstitutionInclusion {g h : Nat} (Γ Δ : F.Con g) (p : g ≤ h) (data-rank : Nat) =
  Tables.Unary data-rank (Substitutions.At.enumeration Γ Δ)
    (Substitutions.At.enumeration (F.includeCon p Γ) (F.includeCon p Δ))
    (F.includeSub {Γ = Γ} {Δ = Δ} p)
