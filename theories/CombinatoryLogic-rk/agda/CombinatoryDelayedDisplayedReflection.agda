{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDisplayedReflection where

-- Actual source equalities reflect to the independent direct certificates.
-- Finite proof existence is truncated; no arbitrary native Church inhabitant
-- or unscoped finite derivation is reflected by this theorem.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (fromPathP; subst-filler)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Data.Unit using (tt)
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import StrongCombinatory as C
import CombinatoryContextView as SourceView
import CombinatoryOriginalGraph as G
import CombinatoryOriginalConstructors as Form
import CombinatoryOriginalSubstitutionQuotation as Substitution
import CombinatoryOriginalOperationReadout as Operations
import CombinatoryOriginalOperationReflection as Reflection
import CombinatoryDelayedDisplayedQuotation as Display
import CombinatoryDelayedDisplayedContexts as Context
import CombinatoryDelayedDisplayedAlignment as Align
import CombinatoryDelayedDirectCertificates as Direct
import CombinatoryDelayedSyntax as D
import CombinatoryRankedExpansionContexts as Ranked
import CombinatoryRankedExpansionContextLaws as View
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryExpansionTyping as E
import CombinatoryExpansionTypingNative as Native
import NominalOperations as Nominal
private variable n m : Nat

finite : {n : Nat} {A : Fin n → Set} → ((i : Fin n) → ∥ A i ∥₁) → ∥ ((i : Fin n) → A i) ∥₁
finite {zero} p = ∣ (λ ()) ∣₁
finite {suc n} {A} p = PT.rec2 squash₁
  (λ h t → ∣ (λ i → St.fin-cases A i h t) ∣₁) (p fzero) (finite (λ i → p (fsuc i)))

module Interpret (operations : Operations.Operations)
  (empty-image : Operations.Operations.Relation operations C.empty Nominal.ε) where
  private module Back = Reflection.Interpret operations empty-image

  type : {Γ : D.Context n} (Ω : Display.Context Γ) {a b : Nat} {A B : D.Type n}
    (left : Display.Type Ω a A) (right : Display.Type Ω b B)
    → Direct.Form Γ a A → Direct.Form Γ b B
    → _≡_ {A = C.RankedTy (Display.Context.world Ω)}
        (a , Form.Form.type left) (b , Form.Form.type right)
    → ∥ Direct.TypeEq Γ a A b B ∥₁
  type Ω left right p q eq = PT.map (λ beta → Direct.type-equal p q (Native.quote-equality beta))
    (Back.equality (Display.original-context (Display.Context.graph Ω))
      (Form.Form.graph left) (Form.Form.graph right) (cong (λ T → Codes.code (snd T)) eq))

  term : {Γ : D.Context n} (Ω : Display.Context Γ) {a b : Nat} {A B : D.Type n} {t u : D.Term n}
    {leftType : Display.Type Ω a A} {rightType : Display.Type Ω b B}
    (left : Display.Term Ω {r = a} {A = A} leftType t) (right : Display.Term Ω {r = b} {A = B} rightType u)
    → Direct.Has Γ t a A → Direct.Has Γ u b B
    → Display.Term.value left ≡ Display.Term.value right → ∥ Direct.TermEq Γ t a A u b B ∥₁
  term Ω left right p q eq = PT.map (λ beta → Direct.term-equal p q (Native.quote-equality beta))
    (Back.equality (Display.original-context (Display.Context.graph Ω)) (Display.Term.graph left) (Display.Term.graph right) eq)

  sub : {Γ : D.Context n} {Δ : D.Context m} (Ω : Display.Context Γ) (Ψ : Display.Context Δ)
    {σ τ : D.Substitution n m} (left : Display.Sub Ω Ψ σ) (right : Display.Sub Ω Ψ τ)
    → Direct.Sub Γ Δ σ → Direct.Sub Γ Δ τ
    → Substitution.Result.arrow left ≡ Substitution.Result.arrow right → ∥ Direct.SubEq Γ Δ σ τ ∥₁
  sub Ω Ψ left right p q eq = PT.map (Direct.sub-equal p q) (finite λ i → PT.map Native.quote-equality
    (Back.equality (Display.original-context (Display.Context.graph Ω))
      (Substitution.Result.variables left i) (Substitution.Result.variables right i)
      (cong (C.subTm (Display.Context.environment Ψ i)) eq)))

  ranked-context : {Ξ Ζ : Ranked.Context n} {Γ Δ : C.Con}
    {ν : G.Environment n Γ} {μ : G.Environment n Δ}
    → Ranked.Good Ξ → Ranked.Good Ζ
    → Display.ContextGraph Ξ Γ ν → Display.ContextGraph Ζ Δ μ
    → Γ ≡ Δ → ∥ Ranked.Equal Ξ Ζ ∥₁
  ranked-context {zero} {Ξ} {Ζ} p q left right eq = ∣ View.equal Ξ Ζ tt ∣₁
  ranked-context {suc n} {Ξ} {Ζ} p q left right eq =
    let lv = Context.view left
        rv = Context.view right
        lp = fst lv
        rp = fst rv
        lc = fst (snd lv)
        rc = fst (snd rv)
        A = fst (snd (snd lv))
        B = fst (snd (snd rv))
        d = fst (snd (snd (snd lv)))
        e = fst (snd (snd (snd rv)))
        lpath = snd (snd (snd (snd lv)))
        rpath = snd (snd (snd (snd rv)))
        endpoint = sym (cong fst lpath) ∙ eq ∙ cong fst rpath
        declaration = SourceView.extension A B endpoint
        parent-path = cong fst declaration
        parents = Align.aligned lc rc parent-path
        compatible = C.setCon (fst lp) (fst rp) parent-path (cong fst parents)
        declarations = subst (λ q → PathP (λ i → C.RankedTy (q i))
          (View.rank Ξ , A) (View.rank Ζ , B)) compatible (λ i → snd (declaration i))
        moved = subst (λ P → Context.TypeAt P (View.code Ξ) (View.rank Ξ)) parents (Form.form A d)
        moving = λ i → View.rank Ξ , Form.Form.type
          (subst-filler (λ P → Context.TypeAt P (View.code Ξ) (View.rank Ξ)) parents (Form.form A d) i)
        same = sym (fromPathP moving) ∙ fromPathP declarations
        beta = Back.equality (Display.original-context rc) (Form.Form.graph moved) e
          (cong (λ T → Codes.code (snd T)) same)
        lg = Ranked.view-good (subst Ranked.Good (sym (View.exact Ξ)) p)
        rg = Ranked.view-good (subst Ranked.Good (sym (View.exact Ζ)) q)
        previous = ranked-context (fst lg) (fst rg) lc rc parent-path
    in PT.rec2 squash₁ (λ previous beta → ∣ View.equal Ξ Ζ
      (cong fst same , View.related previous , snd lg , snd rg , Native.quote-equality beta) ∣₁) previous beta

  context : {Γ Δ : D.Context n} (Ω : Display.Context Γ) (Ψ : Display.Context Δ)
    → Direct.Good Γ → Direct.Good Δ → Display.Context.world Ω ≡ Display.Context.world Ψ
    → ∥ Direct.ContextEq Γ Δ ∥₁
  context Ω Ψ p q eq = ranked-context p q (Display.Context.graph Ω) (Display.Context.graph Ψ) eq
