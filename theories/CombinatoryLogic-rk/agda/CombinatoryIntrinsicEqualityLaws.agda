{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryIntrinsicEqualityLaws where

-- Structural equality laws retain the independent formation certificates.
open import PTSPrelude
import CombinatoryIntrinsicCertificates as C
import CombinatoryAnnotatedCode
import CombinatoryIntrinsicContextRelation as Contexts
import CombinatoryIntrinsicEquality as E
import CombinatoryExpansionTyping as Expansion

context-refl : ∀ {n} {Γ : C.Context n} → C.Good Γ → E.Context Γ Γ
context-refl C.empty = E.empty
context-refl (C.extend g d p) = E.extend (context-refl g)
  (C.form g d p) (C.form g d p) Expansion.reflexivity
context-sym : ∀ {n} {Γ Δ : C.Context n} → E.Context Γ Δ → E.Context Δ Γ
context-sym E.empty = E.empty
context-sym (E.extend e d f p) = E.extend (context-sym e) f d (Expansion.symmetry p)

context-trans : ∀ {n} {Γ Δ Θ : C.Context n} → E.Context Γ Δ → E.Context Δ Θ → E.Context Γ Θ
context-trans = Contexts.transitive

type-refl : ∀ {n r} {Γ : C.Context n} {D} → C.Form Γ r D → E.Type Γ r D r D
type-refl p = E.type p p Expansion.reflexivity
type-sym : ∀ {n a b} {Γ : C.Context n} {D F} → E.Type Γ a D b F → E.Type Γ b F a D
type-sym (E.type p q e) = E.type q p (Expansion.symmetry e)
type-trans : ∀ {n a b c} {Γ : C.Context n} {D F G}
  → E.Type Γ a D b F → E.Type Γ b F c G → E.Type Γ a D c G
type-trans (E.type p q e) (E.type _ r f) = E.type p r (Expansion.transitivity e f)

term-refl : ∀ {n r} {Γ : C.Context n} {t D} → C.Has Γ t r D → E.Term Γ t r D t r D
term-refl p = E.term p p Expansion.reflexivity
term-sym : ∀ {n a b} {Γ : C.Context n} {t D u F}
  → E.Term Γ t a D u b F → E.Term Γ u b F t a D
term-sym (E.term p q e) = E.term q p (Expansion.symmetry e)
term-trans : ∀ {n a b c} {Γ : C.Context n} {t D u F v G}
  → E.Term Γ t a D u b F → E.Term Γ u b F v c G → E.Term Γ t a D v c G
term-trans (E.term p q e) (E.term _ r f) = E.term p r (Expansion.transitivity e f)

substitution-refl : ∀ {n m} {Γ : C.Context n} {Δ : C.Context m} {σ}
  → C.Sub Γ Δ σ → E.Substitution Γ Δ σ σ
substitution-refl p = E.substitution p p (λ i → Expansion.reflexivity)
substitution-sym : ∀ {n m} {Γ : C.Context n} {Δ : C.Context m} {σ τ}
  → E.Substitution Γ Δ σ τ → E.Substitution Γ Δ τ σ
substitution-sym (E.substitution p q e) = E.substitution q p (λ i → Expansion.symmetry (e i))
substitution-trans : ∀ {n m} {Γ : C.Context n} {Δ : C.Context m} {σ τ ρ}
  → E.Substitution Γ Δ σ τ → E.Substitution Γ Δ τ ρ → E.Substitution Γ Δ σ ρ
substitution-trans (E.substitution p q e) (E.substitution _ r f) =
  E.substitution p r (λ i → Expansion.transitivity (e i) (f i))
