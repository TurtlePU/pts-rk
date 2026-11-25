{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDirectCongruence where

-- Scoped soundness of the remaining finite congruence and decoding laws.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import BoundedReduction as Raw
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedExpansion as X
open import CombinatoryDelayedDirectCertificates
import CombinatoryDelayedDirectPoints as Point
import CombinatoryDelayedDirectData as Data
import CombinatoryDelayedDirectActions as Action
import CombinatoryRankedExpansionContexts as Context
import CombinatoryExpansionTyping as E
import CombinatoryExpansionEquality as Eq
private variable n m l : Nat

decode-action : {Γ : D.Context n} {Δ : D.Context m} {a : Nat}
  {t : D.Term m} {σ : D.Substitution n m}
  → Has Δ t zero (D.Type.universe a) → Sub Γ Δ σ
  → TypeEq Γ a (D.Type.action Δ (D.Type.decode a t) σ)
      a (D.Type.decode a (D.Term.action Δ t σ))
decode-action {Γ = Γ} {Δ} {a} {t} {σ} h p = type-equal
  (Point.type-action {Γ = Γ} {Δ = Δ} {r = a} {A = D.Type.decode a t} {σ = σ}
    (Point.type-decode {Γ = Δ} {r = a} {t = t} h) p)
  (Point.type-decode {Γ = Γ} {r = a} {t = D.Term.action Δ t σ}
    (Point.term-convert {Γ = Γ} {a = zero} {b = zero}
      {A = D.Type.action Δ (D.Type.universe a) σ} {B = D.Type.universe a}
      {t = D.Term.action Δ t σ}
      (Point.term-action {Γ = Γ} {Δ = Δ} {r = zero} {A = D.Type.universe a} {t = t} {σ = σ} h p)
      (Action.universe-action {Γ = Γ} {Δ = Δ} {σ = σ} p a))) E.reflexivity

context-extension-congruence : {Γ Δ : D.Context n} {a : Nat} {A B : D.Type n}
  → ContextEq Γ Δ → TypeEq Γ a A a B → Form Δ a B
  → ContextEq (D.Context.extend Γ a A) (D.Context.extend Δ a B)
context-extension-congruence e p q = Context.extend e (Form.sorted (TypeEq.left p)) (Form.sorted q) (TypeEq.equal p)

decode-congruence : {Γ : D.Context n} {a : Nat} {t u : D.Term n}
  → TermEq Γ t zero (D.Type.universe a) u zero (D.Type.universe a)
  → TypeEq Γ a (D.Type.decode a t) a (D.Type.decode a u)
decode-congruence {Γ = Γ} {a} {t} {u} e = type-equal
  (Point.type-decode {Γ = Γ} {r = a} {t = t} (TermEq.left e))
  (Point.type-decode {Γ = Γ} {r = a} {t = u} (TermEq.right e)) (TermEq.equal e)

type-action-congruence : {Γ : D.Context n} {Δ : D.Context m} {a b : Nat}
  {A B : D.Type m} {σ τ : D.Substitution n m}
  → TypeEq Δ a A b B → SubEq Γ Δ σ τ
  → TypeEq Γ a (D.Type.action Δ A σ) b (D.Type.action Δ B τ)
type-action-congruence {Γ = Γ} {Δ} {a} {b} {A} {B} {σ} {τ} p e = type-equal
  (Point.type-action {Γ = Γ} {Δ = Δ} {r = a} {A = A} {σ = σ} (TypeEq.left p) (SubEq.left e))
  (Point.type-action {Γ = Γ} {Δ = Δ} {r = b} {A = B} {σ = τ} (TypeEq.right p) (SubEq.right e))
  (Eq.replace-congruence {σ = E.at (X.substitution σ)} {τ = E.at (X.substitution τ)} (SubEq.equal e) (TypeEq.equal p))

term-action-congruence : {Γ : D.Context n} {Δ : D.Context m} {a b : Nat}
  {A B : D.Type m} {t u : D.Term m} {σ τ : D.Substitution n m}
  → TermEq Δ t a A u b B → SubEq Γ Δ σ τ
  → TermEq Γ (D.Term.action Δ t σ) a (D.Type.action Δ A σ)
      (D.Term.action Δ u τ) b (D.Type.action Δ B τ)
term-action-congruence {Γ = Γ} {Δ} {a} {b} {A} {B} {t} {u} {σ} {τ} p e = term-equal
  (Point.term-action {Γ = Γ} {Δ = Δ} {r = a} {A = A} {t = t} {σ = σ} (TermEq.left p) (SubEq.left e))
  (Point.term-action {Γ = Γ} {Δ = Δ} {r = b} {A = B} {t = u} {σ = τ} (TermEq.right p) (SubEq.right e))
  (Eq.replace-congruence {σ = E.at (X.substitution σ)} {τ = E.at (X.substitution τ)} (SubEq.equal e) (TermEq.equal p))

composition-congruence : {Γ : D.Context n} {Δ : D.Context m} {Θ : D.Context l}
  {σ τ : D.Substitution n m} {υ φ : D.Substitution m l}
  → SubEq Γ Δ σ τ → SubEq Δ Θ υ φ
  → SubEq Γ Θ (D.Substitution.compose Δ σ υ) (D.Substitution.compose Δ τ φ)
composition-congruence {Γ = Γ} {Δ} {Θ} {σ} {τ} {υ} {φ} p q = sub-equal
  (Point.sub-compose {Γ = Γ} {Δ = Δ} {Θ = Θ} {σ = σ} {τ = υ} (SubEq.left p) (SubEq.left q))
  (Point.sub-compose {Γ = Γ} {Δ = Δ} {Θ = Θ} {σ = τ} {τ = φ} (SubEq.right p) (SubEq.right q))
  (λ i → E.transitivity (Data.equal-path (Data.map-at (E.at (X.substitution σ)) (X.substitution υ) i))
    (E.transitivity (Eq.replace-congruence {σ = E.at (X.substitution σ)} {τ = E.at (X.substitution τ)}
      (SubEq.equal p) (SubEq.equal q i))
      (Data.equal-path (sym (Data.map-at (E.at (X.substitution τ)) (X.substitution φ) i)))))

pair-congruence : {Γ : D.Context n} {Δ : D.Context m} {a : Nat} {A B : D.Type m}
  {σ τ : D.Substitution n m} {x y : D.Term n}
  → TypeEq Δ a A a B → SubEq Γ Δ σ τ
  → TermEq Γ x a (D.Type.action Δ A σ) y a (D.Type.action Δ B τ)
  → SubEq Γ (D.Context.extend Δ a A) (D.Substitution.pair a A σ x) (D.Substitution.pair a B τ y)
pair-congruence {Γ = Γ} {Δ} {a} {A} {B} {σ} {τ} {x} {y} p q e = sub-equal
  (Point.sub-pair {Γ = Γ} {Δ = Δ} {r = a} {A = A} {σ = σ} {t = x}
    (SubEq.left q) (TypeEq.left p) (TermEq.left e))
  (Point.sub-context {Γ = Γ} {Δ = Γ} {Θ = D.Context.extend Δ a B} {Ξ = D.Context.extend Δ a A}
    {σ = D.Substitution.pair a B τ y}
    (Context.reflexivity (Sub.domain (SubEq.left q)))
    (Context.symmetry (context-extension-congruence {Γ = Δ} {Δ = Δ} {a = a} {A = A} {B = B}
      (Context.reflexivity (Form.good (TypeEq.left p))) p (TypeEq.right p)))
    (Point.sub-pair {Γ = Γ} {Δ = Δ} {r = a} {A = B} {σ = τ} {t = y}
      (SubEq.right q) (TypeEq.right p) (TermEq.right e)))
  (λ i → St.fin-cases
    (λ i → E.Equal (E.at (E.cons (X.term x) (X.substitution σ)) i)
      (E.at (E.cons (X.term y) (X.substitution τ)) i)) i (TermEq.equal e) (SubEq.equal q))

weakening-congruence : {Γ : D.Context n} {a : Nat} {A B : D.Type n}
  → TypeEq Γ a A a B
  → SubEq (D.Context.extend Γ a A) Γ (D.Substitution.weakening Γ a A) (D.Substitution.weakening Γ a B)
weakening-congruence {Γ = Γ} {a} {A} {B} p = sub-equal
  (Point.sub-weakening {Γ = Γ} {r = a} {A = A} (TypeEq.left p))
  (Point.sub-context {Γ = D.Context.extend Γ a B} {Δ = D.Context.extend Γ a A} {Θ = Γ} {Ξ = Γ}
    {σ = D.Substitution.weakening Γ a B}
    (Context.symmetry (context-extension-congruence {Γ = Γ} {Δ = Γ} {a = a} {A = A} {B = B}
      (Context.reflexivity (Form.good (TypeEq.left p))) p (TypeEq.right p)))
    (Context.reflexivity (Form.good (TypeEq.left p)))
    (Point.sub-weakening {Γ = Γ} {r = a} {A = B} (TypeEq.right p))) (λ _ → E.reflexivity)

identity-context-congruence : {Γ Δ : D.Context n} → ContextEq Γ Δ
  → SubEq Γ Γ (D.Substitution.identity Γ) (D.Substitution.identity Δ)
identity-context-congruence {Γ = Γ} {Δ} e = sub-equal
  (Point.sub-identity {Γ = Γ} (Context.left e))
  (Point.sub-context {Γ = Δ} {Δ = Γ} {Θ = Δ} {Ξ = Γ} {σ = D.Substitution.identity Δ}
    (Context.symmetry e) (Context.symmetry e) (Point.sub-identity {Γ = Δ} (Context.right e))) (λ _ → E.reflexivity)

empty-context-congruence : {Γ Δ : D.Context n} → ContextEq Γ Δ
  → SubEq Γ D.empty-context (D.Substitution.empty Γ) (D.Substitution.empty Δ)
empty-context-congruence {Γ = Γ} {Δ} e = sub-equal
  (Point.sub-empty {Γ = Γ} (Context.left e))
  (Point.sub-context {Γ = Δ} {Δ = Γ} {Θ = D.empty-context} {Ξ = D.empty-context} {σ = D.Substitution.empty Δ}
    (Context.symmetry e) Context.empty (Point.sub-empty {Γ = Δ} (Context.right e))) (λ ())
