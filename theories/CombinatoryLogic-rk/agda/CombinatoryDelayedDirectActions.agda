{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDirectActions where

-- Independent direct action/category laws. The computational syntax stays
-- delayed; equalities concern its literal proof-side expansion.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import BoundedReduction as Raw
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedExpansion as X
open import CombinatoryDelayedDirectCertificates
import CombinatoryDelayedDirectPoints as Point
import CombinatoryDelayedDirectData as Data
open Data using (equal-path)
import CombinatoryExpansionTyping as E
private variable n m l k : Nat

identity-left : {Γ : D.Context n} {Δ : D.Context m} {σ : D.Substitution n m}
  → Sub Γ Δ σ → SubEq Γ Δ (D.Substitution.compose Δ σ (D.Substitution.identity Δ)) σ
identity-left {m = m} {Γ} {Δ} {σ} p = sub-equal
  (Point.sub-compose {Γ = Γ} {Δ = Δ} {Θ = Δ} {σ = σ} {τ = D.Substitution.identity Δ}
    p (Point.sub-identity {Γ = Δ} (Sub.codomain p))) p
  (λ i → equal-path (Data.map-at (E.at (X.substitution σ)) (X.tabulate m Raw.var) i
    ∙ cong (Raw.replace (E.at (X.substitution σ))) (Data.tabulate-at m Raw.var i)))

identity-right : {Γ : D.Context n} {Δ : D.Context m} {σ : D.Substitution n m}
  → Sub Γ Δ σ → SubEq Γ Δ (D.Substitution.compose Γ (D.Substitution.identity Γ) σ) σ
identity-right {Γ = Γ} {Δ} {σ} p = sub-equal
  (Point.sub-compose {Γ = Γ} {Δ = Γ} {Θ = Δ} {σ = D.Substitution.identity Γ} {τ = σ}
    (Point.sub-identity {Γ = Γ} (Sub.domain p)) p) p
  (λ i → equal-path (Data.map-at _ (X.substitution σ) i
    ∙ Data.action-identity (E.at (X.substitution σ) i)))

associativity : {Γ : D.Context n} {Δ : D.Context m} {Θ : D.Context l} {Ξ : D.Context k}
  {σ : D.Substitution n m} {τ : D.Substitution m l} {υ : D.Substitution l k}
  → Sub Γ Δ σ → Sub Δ Θ τ → Sub Θ Ξ υ
  → SubEq Γ Ξ (D.Substitution.compose Θ (D.Substitution.compose Δ σ τ) υ)
      (D.Substitution.compose Δ σ (D.Substitution.compose Θ τ υ))
associativity {Γ = Γ} {Δ} {Θ} {Ξ} {σ} {τ} {υ} p q h = sub-equal
  (Point.sub-compose {Γ = Γ} {Δ = Θ} {Θ = Ξ} {σ = D.Substitution.compose Δ σ τ} {τ = υ}
    (Point.sub-compose {Γ = Γ} {Δ = Δ} {Θ = Θ} {σ = σ} {τ = τ} p q) h)
  (Point.sub-compose {Γ = Γ} {Δ = Δ} {Θ = Ξ} {σ = σ} {τ = D.Substitution.compose Θ τ υ} p
    (Point.sub-compose {Γ = Δ} {Δ = Θ} {Θ = Ξ} {σ = τ} {τ = υ} q h))
  (λ i → let s = X.substitution σ
             t = X.substitution τ
             u = X.substitution υ
    in equal-path (Data.map-at (E.at (X.map (E.at s) t)) u i
      ∙ sym (Data.action-compose s t (E.at u i))
      ∙ sym (cong (Raw.replace (E.at s)) (Data.map-at (E.at t) u i))
      ∙ sym (Data.map-at (E.at s) (X.map (E.at t) u) i)))

empty-uniqueness : {Γ : D.Context n} {σ : D.Substitution n zero}
  → Sub Γ D.empty-context σ → SubEq Γ D.empty-context σ (D.Substitution.empty Γ)
empty-uniqueness {Γ = Γ} p = sub-equal p (Point.sub-empty {Γ = Γ} (Sub.domain p)) (λ ())

type-identity : {Γ : D.Context n} {a : Nat} {A : D.Type n}
  → Form Γ a A → TypeEq Γ a (D.Type.action Γ A (D.Substitution.identity Γ)) a A
type-identity {Γ = Γ} {a} {A} p = type-equal
  (Point.type-action {Γ = Γ} {Δ = Γ} {r = a} {A = A} {σ = D.Substitution.identity Γ}
    p (Point.sub-identity {Γ = Γ} (Form.good p))) p
  (equal-path (Data.action-identity (X.type A)))

type-composition : {Γ : D.Context n} {Δ : D.Context m} {Θ : D.Context l}
  {a : Nat} {A : D.Type l} {σ : D.Substitution n m} {τ : D.Substitution m l}
  → Form Θ a A → Sub Γ Δ σ → Sub Δ Θ τ
  → TypeEq Γ a (D.Type.action Δ (D.Type.action Θ A τ) σ)
      a (D.Type.action Θ A (D.Substitution.compose Δ σ τ))
type-composition {Γ = Γ} {Δ} {Θ} {a} {A} {σ} {τ} h p q = type-equal
  (Point.type-action {Γ = Γ} {Δ = Δ} {r = a} {A = D.Type.action Θ A τ} {σ = σ}
    (Point.type-action {Γ = Δ} {Δ = Θ} {r = a} {A = A} {σ = τ} h q) p)
  (Point.type-action {Γ = Γ} {Δ = Θ} {r = a} {A = A} {σ = D.Substitution.compose Δ σ τ}
    h (Point.sub-compose {Γ = Γ} {Δ = Δ} {Θ = Θ} {σ = σ} {τ = τ} p q))
  (equal-path (Data.action-compose (X.substitution σ) (X.substitution τ) (X.type A)))

term-identity : {Γ : D.Context n} {a : Nat} {A : D.Type n} {t : D.Term n}
  → Has Γ t a A → TermEq Γ (D.Term.action Γ t (D.Substitution.identity Γ))
      a (D.Type.action Γ A (D.Substitution.identity Γ)) t a A
term-identity {Γ = Γ} {a} {A} {t} p = term-equal
  (Point.term-action {Γ = Γ} {Δ = Γ} {r = a} {A = A} {t = t} {σ = D.Substitution.identity Γ}
    p (Point.sub-identity {Γ = Γ} (Form.good (Has.classifier p)))) p
  (equal-path (Data.action-identity (X.term t)))

term-composition : {Γ : D.Context n} {Δ : D.Context m} {Θ : D.Context l}
  {a : Nat} {A : D.Type l} {t : D.Term l} {σ : D.Substitution n m} {τ : D.Substitution m l}
  → Has Θ t a A → Sub Γ Δ σ → Sub Δ Θ τ
  → TermEq Γ (D.Term.action Δ (D.Term.action Θ t τ) σ)
      a (D.Type.action Δ (D.Type.action Θ A τ) σ)
      (D.Term.action Θ t (D.Substitution.compose Δ σ τ)) a (D.Type.action Θ A (D.Substitution.compose Δ σ τ))
term-composition {Γ = Γ} {Δ} {Θ} {a} {A} {t} {σ} {τ} h p q = term-equal
  (Point.term-action {Γ = Γ} {Δ = Δ} {r = a} {A = D.Type.action Θ A τ} {t = D.Term.action Θ t τ} {σ = σ}
    (Point.term-action {Γ = Δ} {Δ = Θ} {r = a} {A = A} {t = t} {σ = τ} h q) p)
  (Point.term-action {Γ = Γ} {Δ = Θ} {r = a} {A = A} {t = t} {σ = D.Substitution.compose Δ σ τ}
    h (Point.sub-compose {Γ = Γ} {Δ = Δ} {Θ = Θ} {σ = σ} {τ = τ} p q))
  (equal-path (Data.action-compose (X.substitution σ) (X.substitution τ) (X.term t)))

universe-action : {Γ : D.Context n} {Δ : D.Context m} {σ : D.Substitution n m}
  → Sub Γ Δ σ → (i : Nat) → TypeEq Γ zero (D.Type.action Δ (D.Type.universe i) σ) zero (D.Type.universe i)
universe-action {Γ = Γ} {Δ} {σ} p i = type-equal
  (Point.type-action {Γ = Γ} {Δ = Δ} {r = zero} {A = D.Type.universe i} {σ = σ}
    (Point.type-universe {Γ = Δ} (Sub.codomain p) i) p)
  (Point.type-universe {Γ = Γ} (Sub.domain p) i) E.reflexivity

universe-term-action : {Γ : D.Context n} {Δ : D.Context m} {σ : D.Substitution n m}
  → Sub Γ Δ σ → (i : Nat)
  → TermEq Γ (D.Term.action Δ (D.Term.universe i) σ) zero (D.Type.action Δ (D.Type.universe zero) σ)
      (D.Term.universe i) zero (D.Type.universe zero)
universe-term-action {Γ = Γ} {Δ} {σ} p i = term-equal
  (Point.term-action {Γ = Γ} {Δ = Δ} {r = zero} {A = D.Type.universe zero} {t = D.Term.universe i} {σ = σ}
    (Point.term-universe {Γ = Δ} (Sub.codomain p) i) p)
  (Point.term-universe {Γ = Γ} (Sub.domain p) i) E.reflexivity

decode-universe : {Γ : D.Context n} → Good Γ → (i : Nat)
  → TypeEq Γ zero (D.Type.decode zero (D.Term.universe i)) zero (D.Type.universe i)
decode-universe {Γ = Γ} g i = type-equal
  (Point.type-decode {Γ = Γ} {r = zero} {t = D.Term.universe i} (Point.term-universe {Γ = Γ} g i))
  (Point.type-universe {Γ = Γ} g i) E.reflexivity
