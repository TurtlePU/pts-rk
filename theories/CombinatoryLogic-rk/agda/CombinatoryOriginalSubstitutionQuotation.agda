{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryOriginalSubstitutionQuotation where

-- Quote an actual original typed substitution against constructor-aligned
-- source contexts. The proof constructs each source pair guard from the
-- already quoted original subject and its literal substituted classifier.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import StrongCombinatory as C
import CombinatoryOriginalGraph as G
import CombinatoryOriginalContexts as Context
import CombinatoryOriginalOperationReadout as Operations
import CombinatoryOriginalOperationComparison as Comparison
import CombinatoryRealizationRawSoundness as Sound
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryApplication as Application
import SCoherence as Category
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as Algebra
import BoundedReduction as Raw
private variable n m : Nat
private variable Γ Δ : C.Con

record Result (ν : G.Environment n Γ) (μ : G.Environment m Δ)
  (σ : Fin m → N.Term n) : Set where
  constructor result
  field
    arrow : C.Sub Γ Δ
    variables : (i : Fin m) → G.Graph ν (σ i) (C.subTm (μ i) arrow)

weak-projection : ∀ {Γ Δ r} {A : C.Ty Δ r} (σ : C.Sub Γ (C.ext Δ A))
  → C.comp (C.wk A) σ ≡ C.fstS σ
weak-projection σ = sym (Category.fst-natural C.id σ) ∙ cong C.fstS (C.id-left σ)

extensional : {Ξ : N.Context m} {μ : G.Environment m Δ}
  → Context.Context Ξ Δ μ → (σ τ : C.Sub Γ Δ)
  → ((i : Fin m) → C.subTm (μ i) σ ≡ C.subTm (μ i) τ) → σ ≡ τ
extensional Context.empty σ τ eq = C.eta-empty σ ∙ sym (C.eta-empty τ)
extensional (Context.extend {ν = μ} c D d) σ τ eq = Category.sub-ext σ τ
  (extensional c (C.fstS σ) (C.fstS τ) (λ i →
    sym (C.tm-comp (μ i) (C.wk D) σ ∙ cong (C.subTm (μ i)) (weak-projection σ))
    ∙ eq (fsuc i)
    ∙ C.tm-comp (μ i) (C.wk D) τ ∙ cong (C.subTm (μ i)) (weak-projection τ)))
  (sym (Category.q-sub σ) ∙ eq fzero ∙ Category.q-sub τ)

module Interpret (operations : Operations.Operations) (readout : Sound.Readout)
  (scoped : Operations.Scoped operations readout) where
  private module Quote = Comparison.Interpret operations readout scoped

  build : {Ξ : N.Context n} {Θ : N.Context m}
    {ν : G.Environment n Γ} {μ : G.Environment m Δ}
    → Context.Context Ξ Γ ν → Context.Context Θ Δ μ
    → (σ : Fin m → N.Term n) → Sub.TypedSub Θ Ξ σ → Result ν μ σ
  build c Context.empty σ p = result C.eps (λ ())
  build {Ξ = Ξ} {ν = ν} c (Context.extend {Ξ = Θ} {ν = μ} {r = a} {A = A} d D gD) σ p =
    let tail = λ i → σ (fsuc i)
        ptail = λ i → subst (N.Typ Ξ (σ (fsuc i)))
          (Algebra.replace-rename fsuc σ (N.lookup Θ i)) (p (fsuc i))
        previous = build c d tail ptail
        ρ = Result.arrow previous
        variables = Result.variables previous
        ht = subst (N.Typ Ξ (σ fzero)) (Algebra.replace-rename fsuc σ A) (p fzero)
        t = Quote.typing c ht
        target = G.at-value (sym (Codes.code-substitution D ρ))
          (G.replace ν tail variables (G.natural gD ρ))
        eq = Quote.compare-types ν
          (Context.Typed.rank t , Context.Typed.type t) (a , C.subTy D ρ)
          (Context.Typed.annotation t) target N.beta-refl
        guard = Context.Typed.classifier t ∙ eq
        x = Context.Typed.value t
        pair = C.pair ρ x guard
        here = G.at-value (sym (Application.q-pair ρ x guard)) (Context.Typed.subject t)
        there = λ i → G.at-value
          (sym (C.tm-comp (μ i) (C.wk D) pair
            ∙ cong (C.subTm (μ i)) (Category.wk-pair ρ x guard))) (variables i)
    in result pair (λ i → St.fin-cases
      (λ i → G.Graph ν (σ i) (C.subTm (C.extendEnv μ D i) pair)) i here there)

  equal : {Ξ : N.Context n} {Θ : N.Context m}
    {ν : G.Environment n Γ} {μ : G.Environment m Δ} {σ τ : Fin m → N.Term n}
    (target : Context.Context Θ Δ μ) (left : Result ν μ σ) (right : Result ν μ τ)
    → ((i : Fin m) → N.Beta (σ i) (τ i)) → Result.arrow left ≡ Result.arrow right
  equal {ν = ν} target left right e = extensional target (Result.arrow left) (Result.arrow right)
    (λ i → Quote.compare-values ν _ _ (Result.variables left i) (Result.variables right i) (e i))
