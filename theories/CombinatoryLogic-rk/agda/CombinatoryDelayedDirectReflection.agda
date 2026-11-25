{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDirectReflection where

-- Soundness of the explicit direct formation/reflection methods. The
-- classifier law uses the proved ORIGINAL uniqueness theorem, translated
-- back to the independent equality certificate; no new PTS rule is used.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (~_)
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedExpansion as X
open import CombinatoryDelayedDirectCertificates
import CombinatoryRankedExpansionContexts as Context
import CombinatoryExpansionTyping as E
import CombinatoryExpansionTypeUniqueness as Unique
import CombinatoryIntrinsicCertificates as Old
import CombinatoryAnnotatedCode as A
import BoundedReduction as Raw
private module Code = A.Syntax A.CatalogueAtom
private variable n m : Nat

type-formation : {Γ : D.Context n} {r : Nat} {A : D.Type n}
  → Good Γ → E.Typing (X.context Γ) (X.type A) (Raw.U r) → Form Γ r A
type-formation {Γ = Γ} {r} {A} g p = form g
  (subst (λ Δ → E.Typing Δ (X.type A) (Raw.U r)) (sym (under-exact Γ)) p)
term-formation : {Γ : D.Context n} {r : Nat} {A : D.Type n} {t : D.Term n}
  → Form Γ r A → E.Typing (X.context Γ) (X.term t) (X.type A) → Has Γ t r A
term-formation {Γ = Γ} {A = A} {t} p h = has p
  (subst (λ Δ → E.Typing Δ (X.term t) (X.type A)) (sym (under-exact Γ)) h)
sub-formation : {Γ : D.Context n} {Δ : D.Context m} {σ : D.Substitution n m}
  → Good Γ → Good Δ → E.Substitution (X.context Γ) (X.context Δ) (X.substitution σ) → Sub Γ Δ σ
sub-formation {Γ = Γ} {Δ} {σ} g d p = sub g d
  (transport (λ i → E.Substitution (under-exact Γ (~ i)) (under-exact Δ (~ i)) (X.substitution σ)) p)

classifier-formation : {Γ : D.Context n} {r : Nat} {A : D.Type n} {t : D.Term n}
  → Has Γ t r A → Form Γ r A
classifier-formation = Has.classifier
classifier-equality : {Γ : D.Context n} {a b : Nat} {A B : D.Type n} {t u : D.Term n}
  → TermEq Γ t a A u b B → TypeEq Γ a A b B
classifier-equality p = type-equal (Has.classifier (TermEq.left p)) (Has.classifier (TermEq.right p))
  (Unique.type-stability (Context.wellformed (Form.good (Has.classifier (TermEq.left p))))
    (Has.typed (TermEq.left p)) (Has.typed (TermEq.right p)) (TermEq.equal p))

context-unfold : {Γ : Old.Context n} {r : Nat} {A : Code.Code n}
  → Form (D.Context.base Γ) r (D.Type.base A)
  → ContextEq (D.Context.base (Old.extend Γ r A))
      (D.Context.extend (D.Context.base Γ) r (D.Type.base A))
context-unfold p = Context.reflexivity (Context.extend (Form.good p) (Form.sorted p))
