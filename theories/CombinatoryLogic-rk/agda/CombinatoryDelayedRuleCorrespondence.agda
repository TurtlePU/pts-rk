{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedRuleCorrespondence where

-- The actual finite243 derivations, at scoped encoded indices, have exactly
-- the displayed Strong equality. Reverse rule soundness permits arbitrary
-- intermediate first-order data; no native Church no-junk is asserted.
-- The ordinary operation/readout instance remains an explicit parameter.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (isProp)
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT
import ChurchRuleSyntax as Rule
import CombinatoryDataTree as Tree
import CombinatoryDelayedFormationRules as Rules
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedDirectCertificates as Direct
import CombinatoryDelayedDirectEncoding as Encode
import CombinatoryDelayedDirectEqualityEncoding as Equation
import CombinatoryDelayedRuleSoundness as Reverse
import CombinatoryDelayedDisplayedQuotation as Display
import CombinatoryDelayedDisplayedCorrespondence as DirectCorrespondence
import CombinatoryDelayedDisplayedArities as Arities
import CombinatoryOriginalConstructors as Form
import CombinatoryOriginalSubstitutionQuotation as Substitution
import CombinatoryOriginalOperationReadout as Operations
import CombinatoryRealizationRawSoundness as Sound
import NominalOperations as N
import StrongCombinatory as C
private variable n m : Nat

Certificate : Tree.Tree → Set
Certificate = Rule.Derivation Rules.rules

private
  connect : {A B P : Set} → isProp P → (A → B) → (B → A)
    → Iso ∥ B ∥₁ P → Iso ∥ A ∥₁ P
  connect prop forward backward old = iso
    (λ p → Iso.fun old (PT.map forward p))
    (λ p → PT.map backward (Iso.inv old p))
    (λ _ → prop _ _) (λ _ → squash₁ _ _)

ContextEquation : Arities.Point → Arities.Point → Set
ContextEquation a b = Σ (fst a ≡ fst b) (λ p → Certificate
  (Equation.context-equal (D.context (Arities.code (Arities.move p (snd a))))
    (D.context (Arities.code (snd b)))))

module Interpret (operations : Operations.Operations) (readout : Sound.Readout)
  (scoped : Operations.Scoped operations readout)
  (empty-image : Operations.Operations.Relation operations C.empty N.ε) where
  private module Quote = Display.Interpret operations readout scoped
  private module Equal = DirectCorrespondence.Interpret operations readout scoped empty-image
  private module AllArities = Arities.Interpret operations readout scoped empty-image

  context : (Γ : D.Context n) → Certificate (Encode.valid-context (D.context Γ)) → Display.Context Γ
  context Γ p = Quote.contexts (Reverse.good Γ p)

  type : {Γ : D.Context n} (Ω : Display.Context Γ) {r : Nat} {A : D.Type n}
    → Certificate (Encode.formed (D.context Γ) (Tree.number r) (D.type A)) → Display.Type Ω r A
  type Ω p = Quote.type Ω (Reverse.type p)

  term : {Γ : D.Context n} (Ω : Display.Context Γ) {r : Nat} {A : D.Type n} {t : D.Term n}
    (meaning : Display.Type Ω r A)
    → Certificate (Encode.has (D.context Γ) (D.term t) (Tree.number r) (D.type A))
    → Display.Term Ω {r = r} {A = A} meaning t
  term Ω meaning p = Quote.has Ω meaning (Reverse.term p)

  substitution : {Γ : D.Context n} {Δ : D.Context m}
    (Ω : Display.Context Γ) (Ψ : Display.Context Δ) {σ : D.Substitution n m}
    → Certificate (Encode.substitution (D.context Γ) (D.context Δ) (D.substitution σ))
    → Display.Sub Ω Ψ σ
  substitution Ω Ψ p = Quote.substitution Ω Ψ (Reverse.substitution p)

  contexts : {Γ Δ : D.Context n} (Ω : Display.Context Γ) (Ψ : Display.Context Δ)
    → Direct.Good Γ → Direct.Good Δ
    → Iso ∥ Certificate (Equation.context-equal (D.context Γ) (D.context Δ)) ∥₁
        (Display.Context.world Ω ≡ Display.Context.world Ψ)
  contexts Ω Ψ p q = connect (C.setCon _ _) Reverse.context-equality Equation.context
    (Equal.contexts Ω Ψ p q)

  types : {Γ : D.Context n} (Ω : Display.Context Γ) {a b : Nat} {A B : D.Type n}
    (left : Display.Type Ω a A) (right : Display.Type Ω b B)
    → Direct.Form Γ a A → Direct.Form Γ b B
    → Iso ∥ Certificate (Equation.type-equal (D.context Γ)
        (Tree.number a) (D.type A) (Tree.number b) (D.type B)) ∥₁
      (_≡_ {A = C.RankedTy (Display.Context.world Ω)} (a , Form.Form.type left) (b , Form.Form.type right))
  types Ω left right p q = connect (C.rankedSet _ _) Reverse.type-equality Equation.type
    (Equal.types Ω left right p q)

  terms : {Γ : D.Context n} (Ω : Display.Context Γ) {a b : Nat} {A B : D.Type n} {t u : D.Term n}
    {leftType : Display.Type Ω a A} {rightType : Display.Type Ω b B}
    (left : Display.Term Ω {r = a} {A = A} leftType t) (right : Display.Term Ω {r = b} {A = B} rightType u)
    → Direct.Has Γ t a A → Direct.Has Γ u b B
    → Iso ∥ Certificate (Equation.term-equal (D.context Γ)
        (D.term t) (Tree.number a) (D.type A) (D.term u) (Tree.number b) (D.type B)) ∥₁
      (Display.Term.value left ≡ Display.Term.value right)
  terms Ω left right p q = connect (C.setTm _ _) Reverse.term-equality Equation.term
    (Equal.terms Ω left right p q)

  substitutions : {Γ : D.Context n} {Δ : D.Context m} (Ω : Display.Context Γ) (Ψ : Display.Context Δ)
    {σ τ : D.Substitution n m} (left : Display.Sub Ω Ψ σ) (right : Display.Sub Ω Ψ τ)
    → Direct.Sub Γ Δ σ → Direct.Sub Γ Δ τ
    → Iso ∥ Certificate (Equation.sub-equal (D.context Γ) (D.context Δ) (D.substitution σ) (D.substitution τ)) ∥₁
      (Substitution.Result.arrow left ≡ Substitution.Result.arrow right)
  substitutions Ω Ψ left right p q = connect (C.setSub _ _) Reverse.sub-equality Equation.substitution
    (Equal.substitutions Ω Ψ left right p q)

  all-contexts : (a b : Arities.Point) → Iso ∥ ContextEquation a b ∥₁
    (Arities.world (snd a) ≡ Arities.world (snd b))
  all-contexts a b = connect (C.setCon _ _)
    (λ p → fst p , Reverse.context-equality (snd p))
    (λ p → fst p , Equation.context (snd p)) (AllArities.correspondence a b)
