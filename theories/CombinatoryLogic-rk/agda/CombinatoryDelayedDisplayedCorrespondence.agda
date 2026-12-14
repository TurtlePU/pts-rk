{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDisplayedCorrespondence where

-- Four-sort equality correspondence over existing Strong dependent carriers.
-- These are direct scoped certificates, not all finite-rule derivations or
-- all native Church inhabitants. Source coverage/roundtrips are separate.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (isProp)
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT
import StrongCombinatory as C
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedDirectCertificates as Direct
import CombinatoryDelayedDisplayedQuotation as Display
import CombinatoryDelayedDisplayedContexts as Context
import CombinatoryDelayedDisplayedReflection as Reflection
import CombinatoryOriginalConstructors as Form
import CombinatoryOriginalSubstitutionQuotation as Substitution
import CombinatoryOriginalOperationReadout as Operations
import CombinatoryRealizationRawSoundness as Sound
import NominalOperations as Nominal
private variable n m : Nat

private
  prop-iso : {A B : Set} → isProp A → isProp B → (A → B) → (B → A) → Iso A B
  prop-iso pa pb f g = iso f g (λ b → pb (f (g b)) b) (λ a → pa (g (f a)) a)

module Interpret (operations : Operations.Operations) (readout : Sound.Readout)
  (scoped : Operations.Scoped operations readout)
  (empty-image : Operations.Operations.Relation operations C.empty Nominal.ε) where
  module Quote = Display.Interpret operations readout scoped
  private module ForwardContext = Context.Interpret operations readout scoped
  private module Back = Reflection.Interpret operations empty-image

  contexts : {Γ Δ : D.Context n} (Ω : Display.Context Γ) (Ψ : Display.Context Δ)
    → Direct.Good Γ → Direct.Good Δ
    → Iso ∥ Direct.ContextEq Γ Δ ∥₁ (Display.Context.world Ω ≡ Display.Context.world Ψ)
  contexts Ω Ψ p q = prop-iso squash₁ (C.setCon _ _)
    (PT.rec (C.setCon _ _) (λ e → cong fst (ForwardContext.context Ω Ψ e))) (Back.context Ω Ψ p q)

  types : {Γ : D.Context n} (Ω : Display.Context Γ) {a b : Nat} {A B : D.Type n}
    (left : Display.Type Ω a A) (right : Display.Type Ω b B)
    → Direct.Form Γ a A → Direct.Form Γ b B
    → Iso ∥ Direct.TypeEq Γ a A b B ∥₁
        (_≡_ {A = C.RankedTy (Display.Context.world Ω)} (a , Form.Form.type left) (b , Form.Form.type right))
  types Ω left right p q = prop-iso squash₁ (C.rankedSet _ _)
    (PT.rec (C.rankedSet _ _) (Quote.type-equal Ω left right)) (Back.type Ω left right p q)

  terms : {Γ : D.Context n} (Ω : Display.Context Γ) {a b : Nat} {A B : D.Type n} {t u : D.Term n}
    {leftType : Display.Type Ω a A} {rightType : Display.Type Ω b B}
    (left : Display.Term Ω {r = a} {A = A} leftType t) (right : Display.Term Ω {r = b} {A = B} rightType u)
    → Direct.Has Γ t a A → Direct.Has Γ u b B
    → Iso ∥ Direct.TermEq Γ t a A u b B ∥₁ (Display.Term.value left ≡ Display.Term.value right)
  terms Ω left right p q = prop-iso squash₁ (C.setTm _ _)
    (PT.rec (C.setTm _ _) (Quote.term-equal Ω left right)) (Back.term Ω left right p q)

  substitutions : {Γ : D.Context n} {Δ : D.Context m} (Ω : Display.Context Γ) (Ψ : Display.Context Δ)
    {σ τ : D.Substitution n m} (left : Display.Sub Ω Ψ σ) (right : Display.Sub Ω Ψ τ)
    → Direct.Sub Γ Δ σ → Direct.Sub Γ Δ τ
    → Iso ∥ Direct.SubEq Γ Δ σ τ ∥₁ (Substitution.Result.arrow left ≡ Substitution.Result.arrow right)
  substitutions Ω Ψ left right p q = prop-iso squash₁ (C.setSub _ _)
    (PT.rec (C.setSub _ _) (Quote.sub-equal Ω Ψ left right)) (Back.sub Ω Ψ left right p q)
