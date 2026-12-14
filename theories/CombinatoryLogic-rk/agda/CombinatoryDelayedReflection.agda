{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedReflection where

-- Scoped soundness of the finite expansion-reflection schemas. BOTH actual
-- endpoint certificates are retained. This changes equality only, never
-- infers typing by reversing a beta computation.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedEvaluation as Eval
import CombinatoryDelayedExpansion as Expand
import CombinatoryDelayedExpansionAgreement as Agree
open import CombinatoryDelayedCertificates
import CombinatoryIntrinsicCertificates as C
import CombinatoryAnnotatedCode as A
private module Code = A.Syntax A.CatalogueAtom
import CombinatoryIntrinsicEquality as Eq
import CombinatoryIntrinsicEqualityLaws as Laws
import CombinatoryExpansionTyping as E
private variable n m : Nat

type : {Γ : D.Context n} {a b : Nat} {A B : D.Type n}
  → Form Γ a A → Form Γ b B → E.Equal (Expand.type A) (Expand.type B)
  → TypeEq Γ a A b B
type {Γ = Γ} {A = A} {B} p q e = Eq.type p q
  (E.transitivity (Agree.type-certificate (Eval.context Γ) A)
    (E.transitivity e (E.symmetry (Agree.type-certificate (Eval.context Γ) B))))

term : {Γ : D.Context n} {a b : Nat} {A B : D.Type n} {t u : D.Term n}
  → Has Γ t a A → Has Γ u b B → E.Equal (Expand.term t) (Expand.term u)
  → TermEq Γ t a A u b B
term {Γ = Γ} {t = t} {u} p q e = Eq.term p q
  (E.transitivity (Agree.term-certificate (Eval.context Γ) t)
    (E.transitivity e (E.symmetry (Agree.term-certificate (Eval.context Γ) u))))

substitution : {Γ : D.Context n} {Δ : D.Context m} {σ τ : D.Substitution n m}
  → Sub Γ Δ σ → Sub Γ Δ τ
  → ((i : Fin m) → E.Equal (E.at (Expand.substitution σ) i) (E.at (Expand.substitution τ) i))
  → SubEq Γ Δ σ τ
substitution {Γ = Γ} {σ = σ} {τ} p q e = Eq.substitution p q
  (λ i → E.transitivity (Agree.substitution-certificate (Eval.context Γ) σ i)
    (E.transitivity (e i) (E.symmetry (Agree.substitution-certificate (Eval.context Γ) τ i))))

context-extend : {Γ Δ : D.Context n} {a : Nat} {A B : D.Type n}
  → ContextEq Γ Δ → Form Γ a A → Form Δ a B → E.Equal (Expand.type A) (Expand.type B)
  → ContextEq (D.Context.extend Γ a A) (D.Context.extend Δ a B)
context-extend {Γ = Γ} {Δ} {A = A} {B} e p q h = Eq.extend e p q
  (E.transitivity (Agree.type-certificate (Eval.context Γ) A)
    (E.transitivity h (E.symmetry (Agree.type-certificate (Eval.context Δ) B))))

context-base : {Γ Δ : C.Context n} → Eq.Context Γ Δ
  → ContextEq (D.Context.base Γ) (D.Context.base Δ)
context-base e = e

context-base-unfold : {Γ : C.Context n} {r : Nat} {A : Code.Code n}
  → C.Form Γ r A
  → ContextEq (D.Context.base (C.extend Γ r A))
      (D.Context.extend (D.Context.base Γ) r (D.Type.base A))
context-base-unfold p = Laws.context-refl
  (C.extend (C.Form.good p) (C.Form.coherent p) (C.Form.sorted p))

-- These source-independent certificate operations implement the remaining
-- finite context symmetry/transitivity methods exactly.
context-symmetry : {Γ Δ : D.Context n} → ContextEq Γ Δ → ContextEq Δ Γ
context-symmetry = Laws.context-sym
context-transitivity : {Γ Δ Θ : D.Context n} → ContextEq Γ Δ → ContextEq Δ Θ → ContextEq Γ Θ
context-transitivity = Laws.context-trans
