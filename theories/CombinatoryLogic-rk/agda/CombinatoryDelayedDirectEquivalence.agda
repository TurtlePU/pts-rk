{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDirectEquivalence where

open import PTSPrelude
open import Cubical.Foundations.Prelude using (~_)
open import FiniteSyntax using (Fin)
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedExpansion as X
open import CombinatoryDelayedDirectCertificates
import CombinatoryDelayedDirectPoints as Point
import CombinatoryRankedExpansionContexts as Context
import CombinatoryRankedExpansionContextLaws as ContextLaws
import CombinatoryExpansionTyping as E
import CombinatoryIntrinsicEquality as OldEq
import CombinatoryIntrinsicCertificates as Old
import CombinatoryAnnotatedCode as A
import CombinatoryIntrinsicActions as OldAction
private module Code = A.Syntax A.CatalogueAtom
private variable n m : Nat

context-reflexivity : {Γ : D.Context n} → Good Γ → ContextEq Γ Γ
context-reflexivity = Context.reflexivity
context-symmetry : {Γ Δ : D.Context n} → ContextEq Γ Δ → ContextEq Δ Γ
context-symmetry = Context.symmetry
context-transitivity : {Γ Δ Θ : D.Context n} → ContextEq Γ Δ → ContextEq Δ Θ → ContextEq Γ Θ
context-transitivity = ContextLaws.transitivity
type-reflexivity : {Γ : D.Context n} {a : Nat} {A : D.Type n} → Form Γ a A → TypeEq Γ a A a A
type-reflexivity p = type-equal p p E.reflexivity
type-symmetry : {Γ : D.Context n} {a b : Nat} {A B : D.Type n} → TypeEq Γ a A b B → TypeEq Γ b B a A
type-symmetry p = type-equal (TypeEq.right p) (TypeEq.left p) (E.symmetry (TypeEq.equal p))
type-transitivity : {Γ : D.Context n} {a b c : Nat} {A B C : D.Type n}
  → TypeEq Γ a A b B → TypeEq Γ b B c C → TypeEq Γ a A c C
type-transitivity p q = type-equal (TypeEq.left p) (TypeEq.right q) (E.transitivity (TypeEq.equal p) (TypeEq.equal q))
term-reflexivity : {Γ : D.Context n} {a : Nat} {A : D.Type n} {t : D.Term n} → Has Γ t a A → TermEq Γ t a A t a A
term-reflexivity p = term-equal p p E.reflexivity
term-symmetry : {Γ : D.Context n} {a b : Nat} {A B : D.Type n} {t u : D.Term n}
  → TermEq Γ t a A u b B → TermEq Γ u b B t a A
term-symmetry p = term-equal (TermEq.right p) (TermEq.left p) (E.symmetry (TermEq.equal p))
term-transitivity : {Γ : D.Context n} {a b c : Nat} {A B C : D.Type n} {t u v : D.Term n}
  → TermEq Γ t a A u b B → TermEq Γ u b B v c C → TermEq Γ t a A v c C
term-transitivity p q = term-equal (TermEq.left p) (TermEq.right q) (E.transitivity (TermEq.equal p) (TermEq.equal q))
sub-reflexivity : {Γ : D.Context n} {Δ : D.Context m} {σ : D.Substitution n m} → Sub Γ Δ σ → SubEq Γ Δ σ σ
sub-reflexivity p = sub-equal p p (λ i → E.reflexivity)
sub-symmetry : {Γ : D.Context n} {Δ : D.Context m} {σ τ : D.Substitution n m} → SubEq Γ Δ σ τ → SubEq Γ Δ τ σ
sub-symmetry p = sub-equal (SubEq.right p) (SubEq.left p) (λ i → E.symmetry (SubEq.equal p i))
sub-transitivity : {Γ : D.Context n} {Δ : D.Context m} {σ τ υ : D.Substitution n m}
  → SubEq Γ Δ σ τ → SubEq Γ Δ τ υ → SubEq Γ Δ σ υ
sub-transitivity p q = sub-equal (SubEq.left p) (SubEq.right q) (λ i → E.transitivity (SubEq.equal p i) (SubEq.equal q i))

type-context : {Γ Δ : D.Context n} {a b : Nat} {A B : D.Type n}
  → ContextEq Γ Δ → TypeEq Γ a A b B → TypeEq Δ a A b B
type-context {Γ = Γ} {Δ} {a} {b} {A} {B} e p = type-equal
  (Point.type-context {Γ = Γ} {Δ = Δ} {r = a} {A = A} e (TypeEq.left p))
  (Point.type-context {Γ = Γ} {Δ = Δ} {r = b} {A = B} e (TypeEq.right p)) (TypeEq.equal p)
term-context : {Γ Δ : D.Context n} {a b : Nat} {A B : D.Type n} {t u : D.Term n}
  → ContextEq Γ Δ → TermEq Γ t a A u b B → TermEq Δ t a A u b B
term-context {Γ = Γ} {Δ} {a} {b} {A} {B} {t} {u} e p = term-equal
  (Point.term-context {Γ = Γ} {Δ = Δ} {r = a} {A = A} {t = t} e (TermEq.left p))
  (Point.term-context {Γ = Γ} {Δ = Δ} {r = b} {A = B} {t = u} e (TermEq.right p)) (TermEq.equal p)
sub-context : {Γ Δ : D.Context n} {Θ Ξ : D.Context m} {σ τ : D.Substitution n m}
  → ContextEq Γ Δ → ContextEq Θ Ξ → SubEq Γ Θ σ τ → SubEq Δ Ξ σ τ
sub-context e f p = sub-equal (Point.sub-context e f (SubEq.left p))
  (Point.sub-context e f (SubEq.right p)) (SubEq.equal p)

base-type : {Γ : Old.Context n} {a b : Nat} {A B : Code.Code n} → OldEq.Type Γ a A b B
  → TypeEq (D.Context.base Γ) a (D.Type.base A) b (D.Type.base B)
base-type p = type-equal (Point.base-type (OldEq.Type.left p)) (Point.base-type (OldEq.Type.right p)) (OldEq.Type.equal p)
base-term : {Γ : Old.Context n} {a b : Nat} {A B t u : Code.Code n} → OldEq.Term Γ t a A u b B
  → TermEq (D.Context.base Γ) (D.Term.base t) a (D.Type.base A) (D.Term.base u) b (D.Type.base B)
base-term p = term-equal (Point.base-term (OldEq.Term.left p)) (Point.base-term (OldEq.Term.right p)) (OldEq.Term.equal p)
base-sub : {Γ : Old.Context n} {Δ : Old.Context m} {σ τ : Old.Images n m} → OldEq.Substitution Γ Δ σ τ
  → SubEq (D.Context.base Γ) (D.Context.base Δ) (D.Substitution.base σ) (D.Substitution.base τ)
base-sub {σ = σ} {τ} p = sub-equal (Point.base-substitution (OldEq.Substitution.left p))
  (Point.base-substitution (OldEq.Substitution.right p))
  (λ i → transport (λ j → E.Equal (OldAction.images-at σ i (~ j)) (OldAction.images-at τ i (~ j))) (OldEq.Substitution.equal p i))
