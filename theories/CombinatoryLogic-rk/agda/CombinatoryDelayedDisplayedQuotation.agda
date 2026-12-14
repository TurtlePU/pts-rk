{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDisplayedQuotation where

-- A displayed interpretation over the ACTUAL dependent Strong carriers.
-- Direct certificates quote their original annotated expansion, retaining
-- declaration ranks and computed classifiers. This does not identify all
-- unscoped finite rule derivations with direct certificates.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import StrongCombinatory as C
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedExpansion as X
import CombinatoryDelayedDirectCertificates as Direct
import CombinatoryRankedExpansionContexts as Ranked
import CombinatoryExpansionTyping as E
import CombinatoryExpansionTypingNative as Native
import CombinatoryOriginalGraph as Graph
import CombinatoryOriginalContexts as Original
import CombinatoryOriginalConstructors as Constructor
import CombinatoryOriginalOperationReadout as Operations
import CombinatoryOriginalOperationComparison as Comparison
import CombinatoryOriginalSubstitutionQuotation as Substitution
import CombinatoryRealizationRawSoundness as Sound
import CombinatoryQuotientTypeCodes as Codes
import NativeTyping as N
private variable n m : Nat

-- The rank is an actual declaration index, not erased context metadata.
data ContextGraph : {n : Nat} → Ranked.Context n → (Γ : C.Con) → Graph.Environment n Γ → Set where
  empty : ContextGraph Ranked.empty C.empty C.emptyEnv
  extend : ∀ {n Γ} {Ξ : Ranked.Context n} {ν : Graph.Environment n Γ} {r A}
    → ContextGraph Ξ Γ ν → (D : C.Ty Γ r) → Graph.Graph ν A (Codes.code D)
    → ContextGraph (Ranked.extend Ξ r A) (C.ext Γ D) (C.extendEnv ν D)

original-context : ∀ {n Γ} {Ξ : Ranked.Context n} {ν : Graph.Environment n Γ}
  → ContextGraph Ξ Γ ν → Original.Context (Native.context (Ranked.erase Ξ)) Γ ν
original-context empty = Original.empty
original-context (extend c D g) = Original.extend (original-context c) D g

record Context (Γ : D.Context n) : Set where
  constructor context
  field
    world : C.Con
    environment : Graph.Environment n world
    graph : ContextGraph (Direct.context Γ) world environment

Type : {Γ : D.Context n} → Context Γ → Nat → D.Type n → Set
Type Ω r A = Constructor.Form (Context.environment Ω) (X.type A) r

record Term {Γ : D.Context n} (Ω : Context Γ) {r : Nat} {A : D.Type n}
  (meaning : Type Ω r A) (t : D.Term n) : Set where
  constructor term
  field
    value : C.Tm (Context.world Ω)
    classifier : C.tyOf value ≡ (r , Constructor.Form.type meaning)
    graph : Graph.Graph (Context.environment Ω) (X.term t) value

Sub : {Γ : D.Context n} {Δ : D.Context m}
  → Context Γ → Context Δ → D.Substitution n m → Set
Sub Ω Ψ σ = Substitution.Result (Context.environment Ω) (Context.environment Ψ) (E.at (X.substitution σ))

module Interpret (operations : Operations.Operations) (readout : Sound.Readout)
  (scoped : Operations.Scoped operations readout) where
  module Quote = Comparison.Interpret operations readout scoped
  private module SubQuote = Substitution.Interpret operations readout scoped

  ranked-context : {Ξ : Ranked.Context n} → Ranked.Good Ξ
    → Σ C.Con (λ Γ → Σ (Graph.Environment n Γ) (ContextGraph Ξ Γ))
  ranked-context Ranked.empty = C.empty , C.emptyEnv , empty
  ranked-context (Ranked.extend {r = r} g p) =
    let old = ranked-context g
        Γ = fst old
        ν = fst (snd old)
        c = snd (snd old)
        D = Quote.form (Quote.typing (original-context c) (Native.sound p))
    in C.ext Γ (Constructor.Form.type D) , C.extendEnv ν (Constructor.Form.type D) ,
      extend c (Constructor.Form.type D) (Constructor.Form.graph D)

  contexts : {Γ : D.Context n} → Direct.Good Γ → Context Γ
  contexts g = let c = ranked-context g in context (fst c) (fst (snd c)) (snd (snd c))

  type : {Γ : D.Context n} (Ω : Context Γ) {r : Nat} {A : D.Type n}
    → Direct.Form Γ r A → Type Ω r A
  type Ω p = Quote.form (Quote.typing (original-context (Context.graph Ω)) (Native.sound (Direct.Form.sorted p)))

  has : {Γ : D.Context n} (Ω : Context Γ) {r : Nat} {A : D.Type n} {t : D.Term n}
    (meaning : Type Ω r A) → Direct.Has Γ t r A → Term Ω {r = r} {A = A} meaning t
  has Ω {r} meaning p =
    let t = Quote.typing (original-context (Context.graph Ω)) (Native.sound (Direct.Has.typed p))
        e = Quote.compare-types (Context.environment Ω)
          (Original.Typed.rank t , Original.Typed.type t) (r , Constructor.Form.type meaning)
          (Original.Typed.annotation t) (Constructor.Form.graph meaning) N.beta-refl
    in term (Original.Typed.value t) (Original.Typed.classifier t ∙ e) (Original.Typed.subject t)

  substitution : {Γ : D.Context n} {Δ : D.Context m}
    (Ω : Context Γ) (Ψ : Context Δ) {σ : D.Substitution n m}
    → Direct.Sub Γ Δ σ → Sub Ω Ψ σ
  substitution Ω Ψ {σ} p = SubQuote.build
    (original-context (Context.graph Ω)) (original-context (Context.graph Ψ))
    (E.at (X.substitution σ)) (Native.sound-sub (Direct.Sub.typed p))

  type-equal : {Γ : D.Context n} (Ω : Context Γ) {a b : Nat} {A B : D.Type n}
    (left : Type Ω a A) (right : Type Ω b B) → Direct.TypeEq Γ a A b B
    → _≡_ {A = C.RankedTy (Context.world Ω)}
        (a , Constructor.Form.type left) (b , Constructor.Form.type right)
  type-equal Ω left right e = Quote.compare-types (Context.environment Ω) _ _
    (Constructor.Form.graph left) (Constructor.Form.graph right) (Native.sound-equality (Direct.TypeEq.equal e))

  term-equal : {Γ : D.Context n} (Ω : Context Γ) {a b : Nat} {A B : D.Type n} {t u : D.Term n}
    {leftType : Type Ω a A} {rightType : Type Ω b B}
    (left : Term Ω {r = a} {A = A} leftType t) (right : Term Ω {r = b} {A = B} rightType u)
    → Direct.TermEq Γ t a A u b B → Term.value left ≡ Term.value right
  term-equal Ω left right e = Quote.compare-values (Context.environment Ω) _ _
    (Term.graph left) (Term.graph right) (Native.sound-equality (Direct.TermEq.equal e))

  sub-equal : {Γ : D.Context n} {Δ : D.Context m} (Ω : Context Γ) (Ψ : Context Δ)
    {σ τ : D.Substitution n m} (left : Sub Ω Ψ σ) (right : Sub Ω Ψ τ)
    → Direct.SubEq Γ Δ σ τ → Substitution.Result.arrow left ≡ Substitution.Result.arrow right
  sub-equal {Γ = Γ} Ω Ψ left right e = SubQuote.equal {Ξ = Native.context (Direct.under Γ)}
    (original-context (Context.graph Ψ)) left right (λ i → Native.sound-equality (Direct.SubEq.equal e i))
