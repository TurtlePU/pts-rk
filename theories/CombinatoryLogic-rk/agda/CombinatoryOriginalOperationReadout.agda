{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryOriginalOperationReadout where

-- Ordinary operation semantics sufficient for interpreting the original
-- annotated syntax graph. No GraphSound, equality reflection, quotation or
-- source completeness theorem is a field. The concrete full source fold
-- supplies these point/operation laws and the scoped readout comparison.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import CombinatoryOriginalGraph as G
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryQuotientAbstraction as Lambda
import CombinatoryRealizationRawSoundness as Sound
import NominalOperations as N
open import NominalStructure using (body; code)
import NormalizedNaturalModel as Model
import NativeTyping as Typing
import BoundedReduction as Raw
private module S = Annotated.CatalogueSource

record Operations : Set₁ where
  field
    Relation : C.Con → N.Con → Set
    type : ∀ {Γ a} (γ : N.Con) → Relation Γ γ → C.Ty Γ a → N.Ty γ a
    term : ∀ {Γ} (γ : N.Con) → Relation Γ γ → C.Tm Γ → N.Tm γ
    chosen : (Γ : C.Con) → Σ N.Con (Relation Γ)
    extended : ∀ {Γ a} (γ : N.Con) (w : Relation Γ γ) (A : C.Ty Γ a)
      → Relation (C.ext Γ A) (N.ext γ (type γ w A))
    universe : ∀ {Γ} (γ : N.Con) (w : Relation Γ γ) (i : Nat)
      → body (term γ w (C.univ i)) ≡ Raw.U i
    type-universe : ∀ {Γ} (γ : N.Con) (w : Relation Γ γ) (i : Nat)
      → code (type γ w (C.U i)) ≡ Raw.U i
    type-code : ∀ {Γ a} (γ : N.Con) (w : Relation Γ γ) (A : C.Ty Γ a)
      → body (term γ w (Codes.code A)) ≡ code (type γ w A)
    product : ∀ {Γ a b} (γ : N.Con) (w : Relation Γ γ)
      (A : C.Ty Γ a) (B : C.Ty (C.ext Γ A) b)
      → code (type γ w (C.Pi A B)) ≡ Raw.pi (code (type γ w A))
          (code (type (N.ext γ (type γ w A)) (extended γ w A) B))
    abstraction : ∀ {Γ a} (γ : N.Con) (w : Relation Γ γ)
      (A : C.Ty Γ a) (t : C.Tm (C.ext Γ A))
      → ∥ Typing.Beta (Raw.lam (code (type γ w A))
            (body (term (N.ext γ (type γ w A)) (extended γ w A) t)))
          (body (term γ w (Lambda.abstraction A t))) ∥₁
    application : ∀ {Γ} (γ : N.Con) (w : Relation Γ γ)
      {f x : C.Tm Γ} (d : C.Ap f x)
      → ∥ Typing.Beta (Raw.app (body (term γ w f)) (body (term γ w x)))
          (body (term γ w (C.runAp d))) ∥₁
    newest : ∀ {Γ a} (γ : N.Con) (w : Relation Γ γ) (A : C.Ty Γ a)
      → body (term (N.ext γ (type γ w A)) (extended γ w A) (C.q A)) ≡ Raw.var fzero
    weakening : ∀ {Γ a} (γ : N.Con) (w : Relation Γ γ) (A : C.Ty Γ a) (t : C.Tm Γ)
      → body (term (N.ext γ (type γ w A)) (extended γ w A) (C.subTm t (C.wk A)))
        ≡ Raw.shift (body (term γ w t))

record Scoped (operations : Operations) (readout : Sound.Readout) : Set where
  private module O = Operations operations
  private module I = Sound.Readout readout
  field
    environment : ∀ {n} (Ω : S.Context n) → Σ N.Con (O.Relation (S.world Ω))
    scope : ∀ {n} (Ω : S.Context n) → Model.length (N.rawCon (fst (environment Ω))) ≡ n
    subject : ∀ {n} (Ω : S.Context n) (t : C.Tm (S.world Ω))
      → I.subject Ω t ≡ subst Typing.Term (scope Ω)
          (body (O.term (fst (environment Ω)) (snd (environment Ω)) t))
