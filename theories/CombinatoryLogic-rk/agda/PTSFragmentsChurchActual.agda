{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentsChurchActual where

-- No enumeration or typing premise remains: the exact finite fibre is
-- obtained by the complete original term checker and canonical code bounds.
open import PTSPrelude
open import Cubical.Data.Nat.Order using (_≤_)
import PTSFragments as F
import PTSFragmentFibre as Finite
import PTSFragmentValues as FiniteValues
import PTSFragmentsChurch as Church
import NativeFiniteEnumeratedTables as Tables
import FiniteSubtypeEnumeration as Enum
import NativeChurchChoice as Choice
import NativeTyping as Native
private variable g h r : Nat

module Types {g : Nat} (Γ : F.Con g) (r : Nat) =
  Church.Types Γ r (Finite.Types.enumeration Γ r)

module At {g r : Nat} (Γ : F.Con g) (A : F.Ty Γ r) =
  Church.Fibre Γ A (Finite.At.enumeration Γ A)

module Inclusion {g h r : Nat} (Γ : F.Con g) (A : F.Ty Γ r) (p : g ≤ h) =
  Church.Inclusion Γ A p (Finite.At.enumeration Γ A)
    (Finite.At.enumeration (F.includeCon p Γ) (F.includeTy {Γ = Γ} p A))

-- Whole value codes retain the computed rank, classifier and subject. Their
-- native carrier is a fixed-rank finite choice, not an object-language type
-- into which heterogeneous inhabitants are implicitly coerced.
module Values {g : Nat} (Γ : F.Con g) (data-rank : Nat) where
  enumeration : Enum.Enumeration (F.Tm Γ)
  enumeration = FiniteValues.At.enumeration Γ
  cardinality : Nat
  cardinality = Enum.cardinality enumeration
  code : {n : Nat} → F.Tm Γ → Native.Term n
  code = Tables.code data-rank enumeration
  typed : {n : Nat} (Δ : Native.Context n) (t : F.Tm Γ)
    → Native.Typ Δ (code t) (Choice.choice data-rank cardinality)
  typed Δ = Tables.code-typed Δ data-rank enumeration
  faithful : {n : Nat} (t u : F.Tm Γ)
    → Native.Beta (code {n = n} t) (code u) → t ≡ u
  faithful = Tables.code-beta-injective data-rank enumeration
  reflect : {n : Nat} {t u : F.Tm Γ}
    → t ≡ u → Native.Beta (code {n = n} t) (code u)
  reflect = Tables.code-beta-reflect data-rank enumeration

module ValueInclusion {g h : Nat} (Γ : F.Con g) (p : g ≤ h) (data-rank : Nat) =
  Tables.Unary data-rank (FiniteValues.At.enumeration Γ)
    (FiniteValues.At.enumeration (F.includeCon p Γ)) (F.includeTm {Γ = Γ} p)

module TypeInclusion {g h : Nat} (Γ : F.Con g) (r : Nat) (p : g ≤ h) =
  Tables.Unary zero (Finite.Types.enumeration Γ r)
    (Finite.Types.enumeration (F.includeCon p Γ) r) (F.includeTy {Γ = Γ} p)
