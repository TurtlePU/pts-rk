{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDirectCertificates where

-- Independent scoped semantics for the WHOLE delayed interface. The exact
-- proof-side subject/classifier and every context declaration rank are kept.
-- This is distinct from DelayedCertificates' exact-Eval representation.
-- A quotient representative may be chosen through original/source adequacy;
-- no claim that arbitrary raw typing reconstructs the same annotated code.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedExpansion as X
import CombinatoryRankedExpansionContexts as Context
import CombinatoryExpansionTyping as E
import CombinatoryIntrinsicCertificates as Old
import BoundedReduction as Raw
private variable n m : Nat

context : D.Context n → Context.Context n
context (D.Context.base Γ) = Context.old Γ
context (D.Context.extend Γ r A) = Context.extend (context Γ) r (X.type A)

under : D.Context n → E.Context n
under Γ = Context.erase (context Γ)

under-exact : (Γ : D.Context n) → under Γ ≡ X.context Γ
under-exact (D.Context.base Γ) = Context.erase-old Γ
under-exact (D.Context.extend Γ r A) = cong (λ Δ → E.extend Δ (X.type A)) (under-exact Γ)

Good : D.Context n → Set
Good Γ = Context.Good (context Γ)

record Form (Γ : D.Context n) (r : Nat) (A : D.Type n) : Set where
  constructor form
  field
    good : Good Γ
    sorted : E.Typing (under Γ) (X.type A) (Raw.U r)

record Has (Γ : D.Context n) (t : D.Term n) (r : Nat) (A : D.Type n) : Set where
  constructor has
  field
    classifier : Form Γ r A
    typed : E.Typing (under Γ) (X.term t) (X.type A)

record Sub (Γ : D.Context n) (Δ : D.Context m) (σ : D.Substitution n m) : Set where
  constructor sub
  field
    domain : Good Γ
    codomain : Good Δ
    typed : E.Substitution (under Γ) (under Δ) (X.substitution σ)

ContextEq : D.Context n → D.Context n → Set
ContextEq Γ Δ = Context.Equal (context Γ) (context Δ)

record TypeEq (Γ : D.Context n) (a : Nat) (A : D.Type n) (b : Nat) (B : D.Type n) : Set where
  constructor type-equal
  field
    left : Form Γ a A
    right : Form Γ b B
    equal : E.Equal (X.type A) (X.type B)

record TermEq (Γ : D.Context n) (t : D.Term n) (a : Nat) (A : D.Type n)
  (u : D.Term n) (b : Nat) (B : D.Type n) : Set where
  constructor term-equal
  field
    left : Has Γ t a A
    right : Has Γ u b B
    equal : E.Equal (X.term t) (X.term u)

record SubEq (Γ : D.Context n) (Δ : D.Context m) (σ τ : D.Substitution n m) : Set where
  constructor sub-equal
  field
    left : Sub Γ Δ σ
    right : Sub Γ Δ τ
    equal : (i : Fin m) → E.Equal (E.at (X.substitution σ) i) (E.at (X.substitution τ) i)
