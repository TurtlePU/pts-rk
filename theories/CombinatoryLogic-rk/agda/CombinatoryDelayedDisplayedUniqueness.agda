{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDisplayedUniqueness where

-- Every displayed interpretation of the same data has the same source
-- value. Consequently quotation agrees with each explicit Strong operation
-- in DisplayedOperations, without duplicating a proof for every constructor.
open import PTSPrelude
import StrongCombinatory as C
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedDirectCertificates as Direct
import CombinatoryRankedExpansionContexts as Ranked
import CombinatoryDelayedDisplayedQuotation as Display
import CombinatoryDelayedDisplayedContexts as Context
import CombinatoryOriginalConstructors as Form
import CombinatoryOriginalSubstitutionQuotation as Substitution
import CombinatoryOriginalOperationReadout as Operations
import CombinatoryRealizationRawSoundness as Sound
import NativeTyping as N
private variable n m : Nat

module Interpret (operations : Operations.Operations) (readout : Sound.Readout)
  (scoped : Operations.Scoped operations readout) where
  private module Meaning = Display.Interpret operations readout scoped
  private module Contexts = Context.Interpret operations readout scoped
  private module Arrows = Substitution.Interpret operations readout scoped

  context : {Γ : D.Context n} → Direct.Good Γ → (left right : Display.Context Γ)
    → _≡_ {A = Context.Package n} (Display.Context.world left , Display.Context.environment left)
        (Display.Context.world right , Display.Context.environment right)
  context g left right = Contexts.context left right (Ranked.reflexivity g)

  type : {Γ : D.Context n} (Ω : Display.Context Γ) {a b : Nat} {A : D.Type n}
    (left : Display.Type Ω a A) (right : Display.Type Ω b A)
    → _≡_ {A = C.RankedTy (Display.Context.world Ω)}
        (a , Form.Form.type left) (b , Form.Form.type right)
  type Ω left right = Meaning.Quote.compare-types (Display.Context.environment Ω) _ _
    (Form.Form.graph left) (Form.Form.graph right) N.beta-refl

  term : {Γ : D.Context n} (Ω : Display.Context Γ) {a b : Nat} {A B : D.Type n} {t : D.Term n}
    {leftType : Display.Type Ω a A} {rightType : Display.Type Ω b B}
    (left : Display.Term Ω {r = a} {A = A} leftType t) (right : Display.Term Ω {r = b} {A = B} rightType t)
    → Display.Term.value left ≡ Display.Term.value right
  term Ω left right = Meaning.Quote.compare-values (Display.Context.environment Ω) _ _
    (Display.Term.graph left) (Display.Term.graph right) N.beta-refl

  sub : {Γ : D.Context n} {Δ : D.Context m} (Ω : Display.Context Γ) (Ψ : Display.Context Δ)
    {σ : D.Substitution n m} (left right : Display.Sub Ω Ψ σ)
    → Substitution.Result.arrow left ≡ Substitution.Result.arrow right
  sub {Γ = Γ} Ω Ψ left right = Substitution.extensional (Display.original-context (Display.Context.graph Ψ)) _ _
    (λ i → Meaning.Quote.compare-values (Display.Context.environment Ω) _ _
      (Substitution.Result.variables left i) (Substitution.Result.variables right i) N.beta-refl)

  context-selected : {Γ : D.Context n} (p : Direct.Good Γ) (candidate : Display.Context Γ)
    → _≡_ {A = Context.Package n}
        (Display.Context.world (Meaning.contexts {Γ = Γ} p) , Display.Context.environment (Meaning.contexts {Γ = Γ} p))
        (Display.Context.world candidate , Display.Context.environment candidate)
  context-selected {Γ = Γ} p candidate = context {Γ = Γ} p (Meaning.contexts {Γ = Γ} p) candidate

  type-selected : {Γ : D.Context n} (Ω : Display.Context Γ) {a : Nat} {A : D.Type n}
    (p : Direct.Form Γ a A) (candidate : Display.Type Ω a A)
    → _≡_ {A = C.RankedTy (Display.Context.world Ω)}
        (a , Form.Form.type (Meaning.type Ω p)) (a , Form.Form.type candidate)
  type-selected Ω {a} {A} p candidate = type Ω {a = a} {b = a} {A = A} (Meaning.type Ω {r = a} {A = A} p) candidate

  term-selected : {Γ : D.Context n} (Ω : Display.Context Γ) {a : Nat} {A : D.Type n} {t : D.Term n}
    (meaning : Display.Type Ω a A) (p : Direct.Has Γ t a A)
    (candidate : Display.Term Ω {r = a} {A = A} meaning t)
    → Display.Term.value (Meaning.has Ω {r = a} {A = A} {t = t} meaning p) ≡ Display.Term.value candidate
  term-selected Ω meaning p candidate = term Ω (Meaning.has Ω meaning p) candidate

  sub-selected : {Γ : D.Context n} {Δ : D.Context m} (Ω : Display.Context Γ) (Ψ : Display.Context Δ)
    {σ : D.Substitution n m} (p : Direct.Sub Γ Δ σ) (candidate : Display.Sub Ω Ψ σ)
    → Substitution.Result.arrow (Meaning.substitution Ω Ψ p) ≡ Substitution.Result.arrow candidate
  sub-selected Ω Ψ {σ} p candidate = sub Ω Ψ {σ = σ} (Meaning.substitution Ω Ψ {σ = σ} p) candidate
