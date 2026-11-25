{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedRuleSoundness where

-- Reverse soundness at the actual scoped endpoints of the SAME243 rules.
-- Internal finite derivations may contain arbitrary first-order fields.
-- This is not a no-junk theorem for arbitrary native Church inhabitants.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import CatalogueStages as St
import BoundedReduction
import ChurchRuleSyntax as Rule
import CombinatoryDataTree as Tree
import CombinatoryDelayedFormationRules as Rules
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedExpansion as X
import CombinatoryDelayedDirectCertificates as Direct
import CombinatoryExpansionTyping as E
import CombinatoryExpansionSubstitutions as Finite
import CombinatoryRankedExpansionContexts as Ranked
import CombinatoryRawExpansionData as Raw
import CombinatoryRawDelayedData as L
import CombinatoryRawDelayedContexts as C
import CombinatoryRawDelayedRecovery as Recovery
import CombinatoryBoundedContexts as B
import CombinatoryBoundedAlgebra as M
import CombinatoryBoundedScopedData as Scoped
import CombinatoryBoundedDelayedSoundness as Sound
private variable n m : Nat

form-from : (Γ : D.Context n) (r : Nat) (A : D.Type n)
  → M.Form (C.context (D.context Γ)) r (L.type (D.type A)) → Direct.Form Γ r A
form-from Γ r A p = Direct.form
  (Scoped.at-good (C.context (D.context Γ)) (Direct.context Γ) (Scoped.context Γ) (fst p))
  (Scoped.at-typed (C.context (D.context Γ)) (Direct.context Γ) (Scoped.context Γ)
    (L.type (D.type A)) (Raw.universe r) (X.type A) (BoundedReduction.U r)
    (Recovery.type-exact A) refl (snd p))

has-from : (Γ : D.Context n) (t : D.Term n) (r : Nat) (A : D.Type n)
  → M.Has (C.context (D.context Γ)) (L.term (D.term t)) r (L.type (D.type A)) → Direct.Has Γ t r A
has-from Γ t r A p = Direct.has (form-from Γ r A (fst p))
  (Scoped.at-typed (C.context (D.context Γ)) (Direct.context Γ) (Scoped.context Γ)
    (L.term (D.term t)) (L.type (D.type A)) (X.term t) (X.type A)
    (Recovery.term-exact t) (Recovery.type-exact A) (snd p))

sub-from : (Γ : D.Context n) (Δ : D.Context m) (σ : D.Substitution n m)
  → M.Sub (C.context (D.context Γ)) (C.context (D.context Δ)) (L.images (D.substitution σ)) → Direct.Sub Γ Δ σ
sub-from {m = m} Γ Δ σ p = Direct.sub
  (Scoped.at-good (C.context (D.context Γ)) (Direct.context Γ) (Scoped.context Γ) (fst p))
  (Scoped.at-good (C.context (D.context Δ)) (Direct.context Δ) (Scoped.context Δ) (fst (snd p)))
  (subst (E.Substitution (Direct.under Γ) (Direct.under Δ))
    (cong (Finite.images m) (funExt (Recovery.substitution-exact σ)) ∙ Ranked.images-retract (X.substitution σ))
    (Scoped.at-substitution (C.context (D.context Γ)) (C.context (D.context Δ)) (Direct.context Γ) (Direct.context Δ)
      (Scoped.context Γ) (Scoped.context Δ) (L.images (D.substitution σ)) (snd (snd p))))

good : (Γ : D.Context n) → Rule.Derivation Rules.rules (Tree.tag 40 (Tree.field1 (D.context Γ))) → Direct.Good Γ
good Γ p = Scoped.at-good (C.context (D.context Γ)) (Direct.context Γ) (Scoped.context Γ) (Sound.good p)
type : {Γ : D.Context n} {r : Nat} {A : D.Type n}
  → Rule.Derivation Rules.rules (Tree.tag 41 (Tree.field3 (D.context Γ) (Tree.number r) (D.type A))) → Direct.Form Γ r A
type {Γ = Γ} {r} {A} p = form-from Γ r A
  (subst (λ k → M.Form (C.context (D.context Γ)) k (L.type (D.type A))) (Raw.number-quoted r) (Sound.form p))
term : {Γ : D.Context n} {t : D.Term n} {r : Nat} {A : D.Type n}
  → Rule.Derivation Rules.rules (Tree.tag 42 (Tree.field4 (D.context Γ) (D.term t) (Tree.number r) (D.type A))) → Direct.Has Γ t r A
term {Γ = Γ} {t} {r} {A} p = has-from Γ t r A
  (subst (λ k → M.Has (C.context (D.context Γ)) (L.term (D.term t)) k (L.type (D.type A))) (Raw.number-quoted r) (Sound.has p))
substitution : {Γ : D.Context n} {Δ : D.Context m} {σ : D.Substitution n m}
  → Rule.Derivation Rules.rules (Tree.tag 43 (Tree.field3 (D.context Γ) (D.context Δ) (D.substitution σ))) → Direct.Sub Γ Δ σ
substitution {Γ = Γ} {Δ} {σ} p = sub-from Γ Δ σ (Sound.sub p)

type-equality-from : (Γ : D.Context n) (a b : Nat) (A C₀ : D.Type n)
  → M.TypeEq (C.context (D.context Γ)) a (L.type (D.type A)) b (L.type (D.type C₀)) → Direct.TypeEq Γ a A b C₀
type-equality-from Γ a b A C₀ p = Direct.type-equal (form-from Γ a A (fst p)) (form-from Γ b C₀ (fst (snd p)))
  (Scoped.at-equal (C.context (D.context Γ)) (Direct.context Γ) (Scoped.context Γ)
    (L.type (D.type A)) (L.type (D.type C₀)) (X.type A) (X.type C₀)
    (Recovery.type-exact A) (Recovery.type-exact C₀) (snd (snd p)))
term-equality-from : (Γ : D.Context n) (t u : D.Term n) (a b : Nat) (A C₀ : D.Type n)
  → M.TermEq (C.context (D.context Γ)) (L.term (D.term t)) a (L.type (D.type A)) (L.term (D.term u)) b (L.type (D.type C₀))
  → Direct.TermEq Γ t a A u b C₀
term-equality-from Γ t u a b A C₀ p = Direct.term-equal (has-from Γ t a A (fst p)) (has-from Γ u b C₀ (fst (snd p)))
  (Scoped.at-equal (C.context (D.context Γ)) (Direct.context Γ) (Scoped.context Γ)
    (L.term (D.term t)) (L.term (D.term u)) (X.term t) (X.term u)
    (Recovery.term-exact t) (Recovery.term-exact u) (snd (snd p)))
sub-equality-from : (Γ : D.Context n) (Δ : D.Context m) (σ τ : D.Substitution n m)
  → M.SubEq (C.context (D.context Γ)) (C.context (D.context Δ)) (L.images (D.substitution σ)) (L.images (D.substitution τ))
  → Direct.SubEq Γ Δ σ τ
sub-equality-from Γ Δ σ τ p = Direct.sub-equal (sub-from Γ Δ σ (fst p)) (sub-from Γ Δ τ (fst (snd p)))
  (λ i → Scoped.at-equal (C.context (D.context Γ)) (Direct.context Γ) (Scoped.context Γ)
    (L.at (L.images (D.substitution σ)) (St.index i)) (L.at (L.images (D.substitution τ)) (St.index i))
    (E.at (X.substitution σ) i) (E.at (X.substitution τ) i)
    (Recovery.substitution-exact σ i) (Recovery.substitution-exact τ i) (λ Θ ν valid → snd (snd p) Θ ν valid (St.index i)))

type-equality : {Γ : D.Context n} {a b : Nat} {A C₀ : D.Type n}
  → Rule.Derivation Rules.rules (Tree.tag 45 (Tree.field3 (D.context Γ) (Tree.field2 (Tree.number a) (D.type A)) (Tree.field2 (Tree.number b) (D.type C₀))))
  → Direct.TypeEq Γ a A b C₀
type-equality {Γ = Γ} {a} {b} {A} {C₀} p = type-equality-from Γ a b A C₀
  (transport (λ i → M.TypeEq (C.context (D.context Γ)) (Raw.number-quoted a i) (L.type (D.type A)) (Raw.number-quoted b i) (L.type (D.type C₀))) (Sound.type-equality p))
term-equality : {Γ : D.Context n} {a b : Nat} {A C₀ : D.Type n} {t u : D.Term n}
  → Rule.Derivation Rules.rules (Tree.tag 46 (Tree.field3 (D.context Γ) (Tree.field3 (D.term t) (Tree.number a) (D.type A)) (Tree.field3 (D.term u) (Tree.number b) (D.type C₀))))
  → Direct.TermEq Γ t a A u b C₀
term-equality {Γ = Γ} {a} {b} {A} {C₀} {t} {u} p = term-equality-from Γ t u a b A C₀
  (transport (λ i → M.TermEq (C.context (D.context Γ)) (L.term (D.term t)) (Raw.number-quoted a i) (L.type (D.type A)) (L.term (D.term u)) (Raw.number-quoted b i) (L.type (D.type C₀))) (Sound.term-equality p))
sub-equality : {Γ : D.Context n} {Δ : D.Context m} {σ τ : D.Substitution n m}
  → Rule.Derivation Rules.rules (Tree.tag 47 (Tree.field4 (D.context Γ) (D.context Δ) (D.substitution σ) (D.substitution τ))) → Direct.SubEq Γ Δ σ τ
sub-equality {Γ = Γ} {Δ} {σ} {τ} p = sub-equality-from Γ Δ σ τ (Sound.sub-equality p)

context-equality : {Γ Δ : D.Context n}
  → Rule.Derivation Rules.rules (Tree.tag 44 (Tree.field2 (D.context Γ) (D.context Δ))) → Direct.ContextEq Γ Δ
context-equality {Γ = Γ} {Δ} p = Scoped.at-context (C.context (D.context Γ)) (C.context (D.context Δ))
  (Direct.context Γ) (Direct.context Δ) (Scoped.context Γ) (Scoped.context Δ) (Sound.context-equality p)
