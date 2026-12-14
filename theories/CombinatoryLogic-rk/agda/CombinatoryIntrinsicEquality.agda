{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryIntrinsicEquality where

-- Independent finite equality certificates for all four encoded sorts.
-- Binder syntax occurs only in the proof-side expansion relation. There is
-- no native typing/checker theorem, source path or arbitrary law parameter.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import CombinatoryAnnotatedCode as A
import CombinatoryIntrinsicCertificates as C
import CombinatoryExpansionTyping as E
private module Code = A.Syntax A.CatalogueAtom
private variable n m : Nat

Images : C.Images n m → C.Images n m → Set
Images σ τ = (i : Fin _) → E.Equal (C.expand (C.at σ i)) (C.expand (C.at τ i))

data Context : C.Context n → C.Context n → Set where
  empty : Context C.empty C.empty
  extend : {Γ Δ : C.Context n} {r : Nat} {D F : Code.Code n}
    → Context Γ Δ → C.Form Γ r D → C.Form Δ r F
    → E.Equal (C.expand D) (C.expand F)
    → Context (C.extend Γ r D) (C.extend Δ r F)

record Type (Γ : C.Context n) (a : Nat) (D : Code.Code n) (b : Nat) (F : Code.Code n) : Set where
  constructor type
  field
    left : C.Form Γ a D
    right : C.Form Γ b F
    equal : E.Equal (C.expand D) (C.expand F)

record Term (Γ : C.Context n) (t : Code.Code n) (a : Nat) (D : Code.Code n)
  (u : Code.Code n) (b : Nat) (F : Code.Code n) : Set where
  constructor term
  field
    left : C.Has Γ t a D
    right : C.Has Γ u b F
    equal : E.Equal (C.expand t) (C.expand u)

record Substitution (Γ : C.Context n) (Δ : C.Context m) (σ τ : C.Images n m) : Set where
  constructor substitution
  field
    left : C.Sub Γ Δ σ
    right : C.Sub Γ Δ τ
    equal : Images σ τ
