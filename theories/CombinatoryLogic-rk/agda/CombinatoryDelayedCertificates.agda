{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedCertificates where

-- Scoped meaning of delayed operation data in the unchanged independent
-- certificates. These definitions do not assert that an arbitrary unscoped
-- Church inhabitant is a scoped certificate. Each point-rule admissibility
-- theorem is proved separately; its native constructor is also separate.
open import PTSPrelude
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedEvaluation as Eval
import CombinatoryIntrinsicCertificates as Old
import CombinatoryAnnotatedCode as A
private module Code = A.Syntax A.CatalogueAtom
import CombinatoryIntrinsicEquality as Eq
private variable n m : Nat

Good : D.Context n → Set
Good Γ = Old.Good (Eval.context Γ)

Form : D.Context n → Nat → D.Type n → Set
Form Γ r A = Old.Form (Eval.context Γ) r (Eval.type-in Γ A)

Has : D.Context n → D.Term n → Nat → D.Type n → Set
Has Γ t r A = Old.Has (Eval.context Γ) (Eval.term-in Γ t) r (Eval.type-in Γ A)

Sub : D.Context n → D.Context m → D.Substitution n m → Set
Sub Γ Δ σ = Old.Sub (Eval.context Γ) (Eval.context Δ) (Eval.substitution-in Γ σ)

ContextEq : D.Context n → D.Context n → Set
ContextEq Γ Δ = Eq.Context (Eval.context Γ) (Eval.context Δ)

TypeEq : (Γ : D.Context n) → Nat → D.Type n → Nat → D.Type n → Set
TypeEq Γ a A b B = Eq.Type (Eval.context Γ) a (Eval.type-in Γ A) b (Eval.type-in Γ B)

TermEq : (Γ : D.Context n) → D.Term n → Nat → D.Type n → D.Term n → Nat → D.Type n → Set
TermEq Γ t a A u b B = Eq.Term (Eval.context Γ)
  (Eval.term-in Γ t) a (Eval.type-in Γ A) (Eval.term-in Γ u) b (Eval.type-in Γ B)

SubEq : (Γ : D.Context n) (Δ : D.Context m) → D.Substitution n m → D.Substitution n m → Set
SubEq Γ Δ σ τ = Eq.Substitution (Eval.context Γ) (Eval.context Δ)
  (Eval.substitution-in Γ σ) (Eval.substitution-in Γ τ)

-- Evaluation and base embedding preserve the old proof indices literally.
base-context : {Γ : Old.Context n} → Old.Good Γ → Good (D.Context.base Γ)
base-context p = p
base-type : {Γ : Old.Context n} {r : Nat} {A : Code.Code n}
  → Old.Form Γ r A → Form (D.Context.base Γ) r (D.Type.base A)
base-type p = p
base-term : {Γ : Old.Context n} {r : Nat} {A t : Code.Code n}
  → Old.Has Γ t r A → Has (D.Context.base Γ) (D.Term.base t) r (D.Type.base A)
base-term p = p
base-substitution : {Γ : Old.Context n} {Δ : Old.Context m} {σ : Old.Images n m}
  → Old.Sub Γ Δ σ → Sub (D.Context.base Γ) (D.Context.base Δ) (D.Substitution.base σ)
base-substitution p = p
