{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDirectPoints where

-- All22 delayed point/typing schemas in the independent direct semantics.
-- The original six rules, finite substitution certificates and proved
-- context transport suffice; no native readout or quotation is a premise.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (~_)
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import BoundedReduction as Raw
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedExpansion as X
open import CombinatoryDelayedDirectCertificates
import CombinatoryRankedExpansionContexts as Context
import CombinatoryIntrinsicCertificates as Old
import CombinatoryAnnotatedCode as A
import CombinatoryExpansionTyping as E
import CombinatoryExpansionSubstitutions as S
import CombinatoryExpansionActions as Action
private module Code = A.Syntax A.CatalogueAtom
private variable n m l : Nat

base-context : {Γ : Old.Context n} → Old.Good Γ → Good (D.Context.base Γ)
base-context = Context.old-good
context-extend : {Γ : D.Context n} {r : Nat} {A : D.Type n}
  → Good Γ → Form Γ r A → Good (D.Context.extend Γ r A)
context-extend g p = Context.extend g (Form.sorted p)
base-type : {Γ : Old.Context n} {r : Nat} {A : Code.Code n}
  → Old.Form Γ r A → Form (D.Context.base Γ) r (D.Type.base A)
base-type {Γ = Γ} {r} {A} p = form (Context.old-good (Old.Form.good p))
  (subst (λ Δ → E.Typing Δ (Old.expand A) (Raw.U r)) (sym (Context.erase-old Γ)) (Old.Form.sorted p))
base-term : {Γ : Old.Context n} {r : Nat} {A t : Code.Code n}
  → Old.Has Γ t r A → Has (D.Context.base Γ) (D.Term.base t) r (D.Type.base A)
base-term {Γ = Γ} {A = A} {t} p = has (base-type (Old.Has.classifier p))
  (subst (λ Δ → E.Typing Δ (Old.expand t) (Old.expand A)) (sym (Context.erase-old Γ)) (Old.Has.typed p))
base-substitution : {Γ : Old.Context n} {Δ : Old.Context m} {σ : Old.Images n m}
  → Old.Sub Γ Δ σ → Sub (D.Context.base Γ) (D.Context.base Δ) (D.Substitution.base σ)
base-substitution {Γ = Γ} {Δ} {σ} p = sub (Context.old-good (Old.Sub.domain p)) (Context.old-good (Old.Sub.codomain p))
  (transport (λ i → E.Substitution (Context.erase-old Γ (~ i)) (Context.erase-old Δ (~ i)) (Old.images σ)) (Old.Sub.typed p))

type-universe : {Γ : D.Context n} → Good Γ → (r : Nat) → Form Γ zero (D.Type.universe r)
type-universe g r = form g (E.universe r)
type-product : {Γ : D.Context n} {a b : Nat} {A : D.Type n} {B : D.Type (suc n)}
  → Form Γ a A → Form (D.Context.extend Γ a A) b B → Form Γ (max (suc a) b) (D.Type.product a b A B)
type-product p q = form (Form.good p) (E.product (Form.sorted p) (Form.sorted q))
type-decode : {Γ : D.Context n} {r : Nat} {t : D.Term n}
  → Has Γ t zero (D.Type.universe r) → Form Γ r (D.Type.decode r t)
type-decode p = form (Form.good (Has.classifier p)) (Has.typed p)
type-action : {Γ : D.Context n} {Δ : D.Context m} {r : Nat} {A : D.Type m} {σ : D.Substitution n m}
  → Form Δ r A → Sub Γ Δ σ → Form Γ r (D.Type.action Δ A σ)
type-action p q = form (Sub.domain q) (Action.action (Action.pointwise (Sub.typed q)) (Form.sorted p))
term-universe : {Γ : D.Context n} → Good Γ → (r : Nat) → Has Γ (D.Term.universe r) zero (D.Type.universe zero)
term-universe {Γ = Γ} g r = has (type-universe {Γ = Γ} g zero) (E.universe r)

tabulate-exact : (m : Nat) (σ : Fin m → E.Shape n) → X.tabulate m σ ≡ S.images m σ
tabulate-exact zero σ = refl
tabulate-exact (suc m) σ = cong (E.cons (σ fzero)) (tabulate-exact m (λ i → σ (fsuc i)))
tabulate-at : (m : Nat) (σ : Fin m → E.Shape n) (i : Fin m) → E.at (X.tabulate m σ) i ≡ σ i
tabulate-at m σ i = cong (λ τ → E.at τ i) (tabulate-exact m σ) ∙ S.lookup m σ i
replace-shift : (t : E.Shape n) → Raw.replace (λ i → Raw.var (fsuc i)) t ≡ Raw.shift t
replace-shift t = sym (S.replace-rename fsuc Raw.var t) ∙ S.replace-id (Raw.shift t)

sub-empty : {Γ : D.Context n} → Good Γ → Sub Γ D.empty-context (D.Substitution.empty Γ)
sub-empty g = sub g Context.empty E.nil
sub-identity : {Γ : D.Context n} → Good Γ → Sub Γ Γ (D.Substitution.identity Γ)
sub-identity {n} {Γ} g = sub g g
  (subst (E.Substitution (under Γ) (under Γ)) (sym (tabulate-exact n Raw.var)) (S.identity (under Γ)))
sub-weakening : {Γ : D.Context n} {r : Nat} {A : D.Type n}
  → Form Γ r A → Sub (D.Context.extend Γ r A) Γ (D.Substitution.weakening Γ r A)
sub-weakening {n} {Γ} {r} {A} p = sub
  (Context.extend (Form.good p) (Form.sorted p)) (Form.good p)
  (subst (E.Substitution (E.extend (under Γ) (X.type A)) (under Γ))
    (sym (tabulate-exact n (λ i → Raw.var (fsuc i))))
    (S.certify (under Γ) (λ i → Raw.var (fsuc i))
      (λ i → subst (E.Typing (E.extend (under Γ) (X.type A)) (Raw.var (fsuc i)))
        (sym (replace-shift (E.lookup (under Γ) i))) (E.free (fsuc i)))))
term-newest : {Γ : D.Context n} {r : Nat} {A : D.Type n}
  → Form Γ r A → Has (D.Context.extend Γ r A) D.Term.newest r
      (D.Type.action Γ A (D.Substitution.weakening Γ r A))
term-newest {n} {Γ} {r} {A} p = has
  (type-action {Γ = D.Context.extend Γ r A} {Δ = Γ} {r = r} {A = A}
    {σ = D.Substitution.weakening Γ r A} p (sub-weakening {Γ = Γ} {r = r} {A = A} p))
  (subst (E.Typing (E.extend (under Γ) (X.type A)) (Raw.var fzero))
    (sym (S.replace-cong _ _ (tabulate-at n (λ i → Raw.var (fsuc i))) (X.type A) ∙ replace-shift (X.type A)))
    (E.free fzero))

sub-pair : {Γ : D.Context n} {Δ : D.Context m} {r : Nat} {A : D.Type m}
  {σ : D.Substitution n m} {t : D.Term n}
  → Sub Γ Δ σ → Form Δ r A → Has Γ t r (D.Type.action Δ A σ)
  → Sub Γ (D.Context.extend Δ r A) (D.Substitution.pair r A σ t)
sub-pair p q h = sub (Sub.domain p) (Context.extend (Sub.codomain p) (Form.sorted q))
  (E.cons (Sub.typed p) (Has.typed h))
map-exact : (σ : Fin m → E.Shape n) (τ : E.Images m l) → X.map σ τ ≡ Action.map σ τ
map-exact σ E.nil = refl
map-exact σ (E.cons t τ) = cong (E.cons (Raw.replace σ t)) (map-exact σ τ)
sub-compose : {Γ : D.Context n} {Δ : D.Context m} {Θ : D.Context l}
  {σ : D.Substitution n m} {τ : D.Substitution m l}
  → Sub Γ Δ σ → Sub Δ Θ τ → Sub Γ Θ (D.Substitution.compose Δ σ τ)
sub-compose {Γ = Γ} {Θ = Θ} {σ = σ} {τ} p q = sub (Sub.domain p) (Sub.codomain q)
  (subst (E.Substitution (under Γ) (under Θ)) (sym (map-exact (E.at (X.substitution σ)) (X.substitution τ)))
    (Action.composition (Sub.typed q) (Sub.typed p)))

single-exact : (x : E.Shape n) → E.at (E.cons x (X.tabulate n Raw.var)) ≡ Raw.single x
single-exact {n} x = funExt λ i → St.fin-cases
  (λ i → E.at (E.cons x (X.tabulate n Raw.var)) i ≡ Raw.single x i) i refl (tabulate-at n Raw.var)
term-application : {Γ : D.Context n} {a b : Nat} {A : D.Type n} {B : D.Type (suc n)} {f x : D.Term n}
  → Form Γ a A → Form (D.Context.extend Γ a A) b B
  → Has Γ f (max (suc a) b) (D.Type.product a b A B) → Has Γ x a A
  → Has Γ (D.Term.application a b A B f x) b (D.Type.action (D.Context.extend Γ a A) B (D.singleton Γ a A x))
term-application {Γ = Γ} {a} {b} {A} {B} {f} {x} p q hf hx = has
  (type-action {Γ = Γ} {Δ = D.Context.extend Γ a A} {r = b} {A = B} {σ = D.singleton Γ a A x} q
    (sub-pair {Γ = Γ} {Δ = Γ} {r = a} {A = A} {σ = D.Substitution.identity Γ} {t = x}
      (sub-identity {Γ = Γ} (Form.good p)) p
      (has (type-action {Γ = Γ} {Δ = Γ} {r = a} {A = A} {σ = D.Substitution.identity Γ}
        p (sub-identity {Γ = Γ} (Form.good p)))
        (subst (E.Typing (under Γ) (X.term x))
          (sym (S.replace-cong _ _ (tabulate-at _ Raw.var) (X.type A) ∙ S.replace-id (X.type A))) (Has.typed hx)))))
  (subst (E.Typing (under Γ) (Raw.app (X.term f) (X.term x)))
    (sym (cong (λ σ → Raw.replace σ (X.type B)) (single-exact (X.term x))))
    (E.application (Has.typed hf) (Has.typed hx)))

term-action : {Γ : D.Context n} {Δ : D.Context m} {r : Nat} {A : D.Type m} {t : D.Term m} {σ : D.Substitution n m}
  → Has Δ t r A → Sub Γ Δ σ → Has Γ (D.Term.action Δ t σ) r (D.Type.action Δ A σ)
term-action {Γ = Γ} {Δ} {r} {A} {t} {σ} p q = has
  (type-action {Γ = Γ} {Δ = Δ} {r = r} {A = A} {σ = σ} (Has.classifier p) q)
  (Action.action (Action.pointwise (Sub.typed q)) (Has.typed p))
term-convert : {Γ : D.Context n} {a b : Nat} {A B : D.Type n} {t : D.Term n}
  → Has Γ t a A → TypeEq Γ a A b B → Has Γ t b B
term-convert p e = has (TypeEq.right e)
  (E.conversion (Has.typed p) (Form.sorted (TypeEq.right e)) (TypeEq.equal e))
type-context : {Γ Δ : D.Context n} {r : Nat} {A : D.Type n}
  → ContextEq Γ Δ → Form Γ r A → Form Δ r A
type-context e p = form (Context.right e) (Context.typing e (Form.sorted p))
term-context : {Γ Δ : D.Context n} {r : Nat} {A : D.Type n} {t : D.Term n}
  → ContextEq Γ Δ → Has Γ t r A → Has Δ t r A
term-context {Γ = Γ} {Δ} {r} {A} e p = has
  (type-context {Γ = Γ} {Δ = Δ} {r = r} {A = A} e (Has.classifier p)) (Context.typing e (Has.typed p))
sub-context : {Γ Δ : D.Context n} {Θ Ξ : D.Context m} {σ : D.Substitution n m}
  → ContextEq Γ Δ → ContextEq Θ Ξ → Sub Γ Θ σ → Sub Δ Ξ σ
sub-context e f p = sub (Context.right e) (Context.right f)
  (Context.codomain f (Context.domain e (Sub.typed p)))
