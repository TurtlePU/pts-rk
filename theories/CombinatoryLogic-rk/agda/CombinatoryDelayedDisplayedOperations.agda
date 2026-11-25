{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDisplayedOperations where

-- The displayed relation uses Strong's own operations. These constructions
-- do not invoke the original quotation algorithm or choose normal syntax.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import StrongCombinatory as C
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedExpansion as X
import CombinatoryDelayedDirectPoints as Direct
import CombinatoryDelayedDirectData as Data
import CombinatoryDelayedDisplayedQuotation as Display
open Display using (Context; Type; Term; Sub)
import CombinatoryOriginalConstructors as Form
import CombinatoryOriginalGraph as G
import CombinatoryOriginalSubstitutionQuotation as Substitution
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryApplication as Application
import CombinatoryLogical as Logical
import SCoherence as Category
import CombinatoryExpansionTyping as E
import BoundedReduction as Raw
private variable n m l : Nat

at-raw : ∀ {n Γ} {ν : G.Environment n Γ} {t u v} → t ≡ u → G.Graph ν t v → G.Graph ν u v
at-raw {ν = ν} {v = v} p = subst (λ t → G.Graph ν t v) p

empty : Context D.empty-context
empty = Display.context C.empty C.emptyEnv Display.empty

extend : {Γ : D.Context n} (Ω : Context Γ) {a : Nat} {A : D.Type n}
  → Type Ω a A → Context (D.Context.extend Γ a A)
extend Ω A = Display.context (C.ext (Context.world Ω) (Form.Form.type A))
  (C.extendEnv (Context.environment Ω) (Form.Form.type A))
  (Display.extend (Context.graph Ω) (Form.Form.type A) (Form.Form.graph A))

universe : {Γ : D.Context n} (Ω : Context Γ) (i : Nat) → Type Ω zero (D.Type.universe i)
universe Ω i = Form.form (C.U i) (G.at-value (sym (Codes.code-universe i)) (G.universe i))

universe-term : {Γ : D.Context n} (Ω : Context Γ) (i : Nat)
  → Term Ω {r = zero} {A = D.Type.universe zero} (universe Ω zero) (D.Term.universe i)
universe-term Ω i = Display.term (C.univ i) refl (G.universe i)

product : {Γ : D.Context n} (Ω : Context Γ) {a b : Nat} {A : D.Type n} {B : D.Type (suc n)}
  (p : Type Ω a A) → Type (extend Ω {a = a} {A = A} p) b B → Type Ω (max (suc a) b) (D.Type.product a b A B)
product Ω p q = Form.form (C.Pi (Form.Form.type p) (Form.Form.type q))
  (G.product (Form.Form.type p) (Form.Form.type q) (Form.Form.graph p) (Form.Form.graph q))

decode : {Γ : D.Context n} (Ω : Context Γ) {a : Nat} {t : D.Term n}
  → Term Ω {r = zero} {A = D.Type.universe a} (universe Ω a) t → Type Ω a (D.Type.decode a t)
decode Ω {a} t = Form.from-code a (Term.value t) (Term.classifier t) (Term.graph t)

type-action : {Γ : D.Context n} {Δ : D.Context m} (Ω : Context Γ) (Ψ : Context Δ)
  {a : Nat} {A : D.Type m} {σ : D.Substitution n m}
  → Type Ψ a A → Sub Ω Ψ σ → Type Ω a (D.Type.action Δ A σ)
type-action Ω Ψ {σ = σ} A s = Form.form (C.subTy (Form.Form.type A) (Substitution.Result.arrow s))
  (G.at-value (sym (Codes.code-substitution (Form.Form.type A) (Substitution.Result.arrow s)))
    (G.replace (Context.environment Ω) (E.at (X.substitution σ)) (Substitution.Result.variables s)
      (G.natural (Form.Form.graph A) (Substitution.Result.arrow s))))

term-action : {Γ : D.Context n} {Δ : D.Context m} (Ω : Context Γ) (Ψ : Context Δ)
  {a : Nat} {A : D.Type m} {t : D.Term m} {σ : D.Substitution n m}
  {p : Type Ψ a A} (x : Term Ψ {r = a} {A = A} p t) (s : Sub Ω Ψ σ)
  → Term Ω {r = a} {A = D.Type.action Δ A σ} (type-action Ω Ψ {a = a} {A = A} {σ = σ} p s) (D.Term.action Δ t σ)
term-action Ω Ψ {σ = σ} x s = Display.term
  (C.subTm (Term.value x) (Substitution.Result.arrow s))
  (cong (λ T → C.subRanked T (Substitution.Result.arrow s)) (Term.classifier x))
  (G.replace (Context.environment Ω) (E.at (X.substitution σ)) (Substitution.Result.variables s)
    (G.natural (Term.graph x) (Substitution.Result.arrow s)))

identity : {Γ : D.Context n} (Ω : Context Γ) → Sub Ω Ω (D.Substitution.identity Γ)
identity {n} Ω = Substitution.result C.id
  (λ i → at-raw (sym (Direct.tabulate-at n Raw.var i))
    (G.at-value (sym (C.tm-id (Context.environment Ω i))) (G.variable-term i)))

empty-sub : {Γ : D.Context n} (Ω : Context Γ) → Sub Ω empty (D.Substitution.empty Γ)
empty-sub Ω = Substitution.result C.eps (λ ())

weakening : {Γ : D.Context n} (Ω : Context Γ) {a : Nat} {A : D.Type n}
  (p : Type Ω a A) → Sub (extend Ω {a = a} {A = A} p) Ω (D.Substitution.weakening Γ a A)
weakening {n} Ω p = Substitution.result (C.wk (Form.Form.type p))
  (λ i → at-raw (sym (Direct.tabulate-at n (λ j → Raw.var (fsuc j)) i)) (G.variable-term (fsuc i)))

newest : {Γ : D.Context n} (Ω : Context Γ) {a : Nat} {A : D.Type n} (p : Type Ω a A)
  → Term (extend Ω {a = a} {A = A} p) {r = a} {A = D.Type.action Γ A (D.Substitution.weakening Γ a A)}
      (type-action (extend Ω {a = a} {A = A} p) Ω {a = a} {A = A} {σ = D.Substitution.weakening Γ a A} p (weakening Ω {a = a} {A = A} p)) D.Term.newest
newest Ω {a} p = Display.term (C.q (Form.Form.type p))
  (C.qGuard (Form.Form.type p) ∙ λ i → a , C.ty-id (C.subTy (Form.Form.type p) (C.wk (Form.Form.type p))) i)
  (G.variable-term fzero)

pair : {Γ : D.Context n} {Δ : D.Context m} (Ω : Context Γ) (Ψ : Context Δ)
  {a : Nat} {A : D.Type m} {σ : D.Substitution n m} {t : D.Term n}
  (p : Type Ψ a A) (s : Sub Ω Ψ σ)
  → Term Ω {r = a} {A = D.Type.action Δ A σ} (type-action Ω Ψ {a = a} {A = A} {σ = σ} p s) t
  → Sub Ω (extend Ψ {a = a} {A = A} p) (D.Substitution.pair a A σ t)
pair Ω Ψ {a} {A} {σ} {t} p s x =
  let ρ = Substitution.Result.arrow s
      v = Term.value x
      guard = Term.classifier x
      tuple = C.pair ρ v guard
      μ = Context.environment Ψ
      here = G.at-value (sym (Application.q-pair ρ v guard)) (Term.graph x)
      there = λ i → G.at-value
        (sym (C.tm-comp (μ i) (C.wk (Form.Form.type p)) tuple
          ∙ cong (C.subTm (μ i)) (Category.wk-pair ρ v guard))) (Substitution.Result.variables s i)
  in Substitution.result tuple (λ i → St.fin-cases
    (λ i → G.Graph (Context.environment Ω) (E.at (E.cons (X.term t) (X.substitution σ)) i)
      (C.subTm (C.extendEnv μ (Form.Form.type p) i) tuple)) i here there)

compose : {Γ : D.Context n} {Δ : D.Context m} {Θ : D.Context l}
  (Ω : Context Γ) (Ψ : Context Δ) (Χ : Context Θ)
  {σ : D.Substitution n m} {τ : D.Substitution m l}
  → Sub Ω Ψ σ → Sub Ψ Χ τ → Sub Ω Χ (D.Substitution.compose Δ σ τ)
compose Ω Ψ Χ {σ} {τ} s t =
  let ρ = Substitution.Result.arrow s
      θ = Substitution.Result.arrow t
  in Substitution.result (C.comp θ ρ) (λ i →
    at-raw (sym (Data.map-at (E.at (X.substitution σ)) (X.substitution τ) i))
      (G.at-value (C.tm-comp (Context.environment Χ i) θ ρ)
        (G.replace (Context.environment Ω) (E.at (X.substitution σ)) (Substitution.Result.variables s)
          (G.natural (Substitution.Result.variables t i) ρ))))

single : {Γ : D.Context n} (Ω : Context Γ) {a : Nat} {A : D.Type n} {x : D.Term n}
  (p : Type Ω a A) → Term Ω {r = a} {A = A} p x → Sub Ω (extend Ω {a = a} {A = A} p) (D.singleton Γ a A x)
single {Γ = Γ} Ω {a} {A} {x} p t = pair Ω Ω {a = a} {A = A} {σ = D.Substitution.identity Γ} {t = x} p (identity Ω)
  (Display.term (Term.value t) (Logical.argument-guard (Form.Form.type p) (Term.value t) (Term.classifier t)) (Term.graph t))

application : {Γ : D.Context n} (Ω : Context Γ) {a b : Nat} {A : D.Type n} {B : D.Type (suc n)}
  {f x : D.Term n} (p : Type Ω a A) (q : Type (extend Ω {a = a} {A = A} p) b B)
  → Term Ω {r = max (suc a) b} {A = D.Type.product a b A B} (product Ω {a = a} {b = b} {A = A} {B = B} p q) f
  → (v : Term Ω {r = a} {A = A} p x)
  → Term Ω {r = b} {A = D.Type.action (D.Context.extend Γ a A) B (D.singleton Γ a A x)}
      (type-action Ω (extend Ω {a = a} {A = A} p) {a = b} {A = B} {σ = D.singleton Γ a A x} q
        (single Ω {a = a} {A = A} {x = x} p v)) (D.Term.application a b A B f x)
application Ω p q f x =
  let ap = C.makeAp (Form.Form.type p) (Form.Form.type q) (Term.classifier f) (Term.classifier x)
  in Display.term (C.runAp ap) refl (G.application ap (Term.graph f) (Term.graph x))
