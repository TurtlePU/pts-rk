{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryGeneratedElimination where

-- Elimination from irrelevant generated certificates. A fold of source
-- derivations descends precisely when it is coherent under proof history.
-- Constructor computation and uniqueness are proved below. This is the
-- packaging eliminator, not a claim that every PTS algebra has that coherence.
open import PTSPrelude
open import Agda.Primitive using (Level)
open import FiniteSyntax using (Fin)
import CombinatoryNormalContextData as Data
import CombinatoryNormalDeduction as Source
import CombinatoryGeneratedNormal as G
import CombinatoryGeneratedSubstitutions as S
import CombinatoryGeneratedEquivalence as E
import CombinatoryGeneratedSubstitutionEquivalence as SE
import CombinatoryNormalGeneratedCompleteness as Complete
import CombinatoryCheckedNormal as K
import CombinatoryAnnotatedCode as A
import CombinatoryInferredResult as Infer
private module T = A.Syntax A.CatalogueAtom
private variable n m r : Nat
private variable ℓ : Level

context-witness : (Γ : G.Con n) → Source.Good (G.Con.telescope Γ)
context-witness Γ = Complete.context (K.context-evidence (E.context Γ))
type-witness : {Γ : G.Con n} (A : G.Ty Γ r) → Source.Form (G.Con.telescope Γ) r (G.Ty.code A)
type-witness {Γ = Γ} A = Complete.form (context-witness Γ) (K.type-evidence (E.type A))
term-witness : {Γ : G.Con n} {A : G.Ty Γ r} (t : G.Tm A)
  → Source.Has (G.Con.telescope Γ) r (G.Ty.code A) (G.Tm.code t)
term-witness {Γ = Γ} {A} t = Complete.term (context-witness Γ) (K.backend-type (E.type A)) (K.backend-term (E.term t))
substitution-witness : {Γ : G.Con n} {Δ : G.Con m} (σ : S.Sub Γ Δ)
  → S.Valid (G.Con.telescope Γ) (G.Con.telescope Δ) (S.Sub.images σ)
substitution-witness σ = SE.complete (SE.substitution σ)

module ContextElim {n : Nat} (P : Data.Telescope n → Set ℓ)
  (step : (Γ : Data.Telescope n) → Source.Good Γ → P Γ)
  (coherent : ∀ Γ p q → step Γ p ≡ step Γ q) where
  fold : (Γ : G.Con n) → P (G.Con.telescope Γ)
  fold Γ = step (G.Con.telescope Γ) (context-witness Γ)
  computation : (Γ : Data.Telescope n) (p : Source.Good Γ) → fold (G.context Γ p) ≡ step Γ p
  computation Γ p = coherent Γ _ p
  unique : (f : (Γ : G.Con n) → P (G.Con.telescope Γ))
    → (∀ Γ p → f (G.context Γ p) ≡ step Γ p) → f ≡ fold
  unique f law = funExt λ Γ → law (G.Con.telescope Γ) (context-witness Γ)

module TypeElim {n r : Nat} (Γ : G.Con n) (P : T.Code n → Set ℓ)
  (step : (A : T.Code n) → Source.Form (G.Con.telescope Γ) r A → P A)
  (coherent : ∀ A p q → step A p ≡ step A q) where
  fold : (A : G.Ty Γ r) → P (G.Ty.code A)
  fold A = step (G.Ty.code A) (type-witness A)
  computation : (A : T.Code n) (p : Source.Form (G.Con.telescope Γ) r A)
    → fold (G.normal-type A p) ≡ step A p
  computation A p = coherent A _ p
  unique : (f : (A : G.Ty Γ r) → P (G.Ty.code A))
    → (∀ A p → f (G.normal-type A p) ≡ step A p) → f ≡ fold
  unique f law = funExt λ A → law (G.Ty.code A) (type-witness A)

module TermElim {n r : Nat} {Γ : G.Con n} (A : G.Ty Γ r) (P : T.Code n → Set ℓ)
  (step : (t : T.Code n) → Source.Has (G.Con.telescope Γ) r (G.Ty.code A) t → P t)
  (coherent : ∀ t p q → step t p ≡ step t q) where
  fold : (t : G.Tm A) → P (G.Tm.code t)
  fold t = step (G.Tm.code t) (term-witness t)
  computation : (t : T.Code n) (p : Source.Has (G.Con.telescope Γ) r (G.Ty.code A) t)
    → fold (G.normal-term t p) ≡ step t p
  computation t p = coherent t _ p
  unique : (f : (t : G.Tm A) → P (G.Tm.code t))
    → (∀ t p → f (G.normal-term t p) ≡ step t p) → f ≡ fold
  unique f law = funExt λ t → law (G.Tm.code t) (term-witness t)

module SubstitutionElim {n m : Nat} (Γ : G.Con n) (Δ : G.Con m) (P : (Fin m → T.Code n) → Set ℓ)
  (step : (σ : Fin m → T.Code n) → S.Valid (G.Con.telescope Γ) (G.Con.telescope Δ) σ → P σ)
  (coherent : ∀ σ p q → step σ p ≡ step σ q) where
  fold : (σ : S.Sub Γ Δ) → P (S.Sub.images σ)
  fold σ = step (S.Sub.images σ) (substitution-witness σ)
  computation : (σ : Fin m → T.Code n) (p : S.Valid (G.Con.telescope Γ) (G.Con.telescope Δ) σ)
    → fold (S.substitution σ p) ≡ step σ p
  computation σ p = coherent σ _ p
  unique : (f : (σ : S.Sub Γ Δ) → P (S.Sub.images σ))
    → (∀ σ p → f (S.substitution σ p) ≡ step σ p) → f ≡ fold
  unique f law = funExt λ σ → law (S.Sub.images σ) (substitution-witness σ)

inferred : {Γ : G.Con n} → G.Value Γ → Infer.Inferred n
inferred v = Infer.inferred (G.Tm.code (G.Value.term v)) (G.Ty.code (G.Value.type v)) (G.Value.rank v)
make : (Γ : G.Con n) (d : Infer.Inferred n)
  → Source.Has (G.Con.telescope Γ) (Infer.Inferred.rank d) (Infer.Inferred.type d) (Infer.Inferred.term d) → G.Value Γ
make Γ d p = G.value (Infer.Inferred.rank d) (G.normal-type (Infer.Inferred.type d) (Source.classifier p))
  (G.normal-term (Infer.Inferred.term d) p)

module ValueElim {n : Nat} (Γ : G.Con n) (P : Infer.Inferred n → Set ℓ)
  (step : (d : Infer.Inferred n)
    → Source.Has (G.Con.telescope Γ) (Infer.Inferred.rank d) (Infer.Inferred.type d) (Infer.Inferred.term d) → P d)
  (coherent : ∀ d p q → step d p ≡ step d q) where
  fold : (v : G.Value Γ) → P (inferred v)
  fold v = step (inferred v) (term-witness (G.Value.term v))
  computation : (d : Infer.Inferred n)
    (p : Source.Has (G.Con.telescope Γ) (Infer.Inferred.rank d) (Infer.Inferred.type d) (Infer.Inferred.term d))
    → fold (make Γ d p) ≡ step d p
  computation d p = coherent d _ p
  unique : (f : (v : G.Value Γ) → P (inferred v))
    → (∀ d p → f (make Γ d p) ≡ step d p) → f ≡ fold
  unique f law = funExt λ v → law (inferred v) (term-witness (G.Value.term v))

-- Coherence is also necessary: two certificates inhabit definitionally the
-- same packaged record, so any constructor-respecting eliminator equates them.
context-coherence : {n : Nat} (P : Data.Telescope n → Set ℓ)
  (step : (Γ : Data.Telescope n) → Source.Good Γ → P Γ)
  (fold : (Γ : G.Con n) → P (G.Con.telescope Γ))
  → (∀ Γ p → fold (G.context Γ p) ≡ step Γ p) → ∀ Γ p q → step Γ p ≡ step Γ q
context-coherence P step fold law Γ p q = sym (law Γ p) ∙ law Γ q

type-coherence : {n r : Nat} (Γ : G.Con n) (P : T.Code n → Set ℓ)
  (step : (A : T.Code n) → Source.Form (G.Con.telescope Γ) r A → P A)
  (fold : (A : G.Ty Γ r) → P (G.Ty.code A))
  → (∀ A p → fold (G.normal-type A p) ≡ step A p) → ∀ A p q → step A p ≡ step A q
type-coherence Γ P step fold law A p q = sym (law A p) ∙ law A q

term-coherence : {n r : Nat} {Γ : G.Con n} (A : G.Ty Γ r) (P : T.Code n → Set ℓ)
  (step : (t : T.Code n) → Source.Has (G.Con.telescope Γ) r (G.Ty.code A) t → P t)
  (fold : (t : G.Tm A) → P (G.Tm.code t))
  → (∀ t p → fold (G.normal-term t p) ≡ step t p) → ∀ t p q → step t p ≡ step t q
term-coherence A P step fold law t p q = sym (law t p) ∙ law t q

substitution-coherence : {n m : Nat} (Γ : G.Con n) (Δ : G.Con m) (P : (Fin m → T.Code n) → Set ℓ)
  (step : (σ : Fin m → T.Code n) → S.Valid (G.Con.telescope Γ) (G.Con.telescope Δ) σ → P σ)
  (fold : (σ : S.Sub Γ Δ) → P (S.Sub.images σ))
  → (∀ σ p → fold (S.substitution σ p) ≡ step σ p) → ∀ σ p q → step σ p ≡ step σ q
substitution-coherence Γ Δ P step fold law σ p q = sym (law σ p) ∙ law σ q

value-coherence : {n : Nat} (Γ : G.Con n) (P : Infer.Inferred n → Set ℓ)
  (step : (d : Infer.Inferred n)
    → Source.Has (G.Con.telescope Γ) (Infer.Inferred.rank d) (Infer.Inferred.type d) (Infer.Inferred.term d) → P d)
  (fold : (v : G.Value Γ) → P (inferred v))
  → (∀ d p → fold (make Γ d p) ≡ step d p) → ∀ d p q → step d p ≡ step d q
value-coherence Γ P step fold law d p q = sym (law d p) ∙ law d q

-- In particular every proposition-valued induction on generated deductions
-- descends, with no separately supplied proof-history condition.
open import Cubical.Foundations.Prelude using (isProp)
module ContextInduction {ℓ : Level} {n : Nat} (P : Data.Telescope n → Set ℓ) (proposition : ∀ Γ → isProp (P Γ))
  (step : (Γ : Data.Telescope n) → Source.Good Γ → P Γ) =
  ContextElim P step (λ Γ p q → proposition Γ (step Γ p) (step Γ q))
module TypeInduction {ℓ : Level} {n r : Nat} (Γ : G.Con n) (P : T.Code n → Set ℓ) (proposition : ∀ A → isProp (P A))
  (step : (A : T.Code n) → Source.Form (G.Con.telescope Γ) r A → P A) =
  TypeElim Γ P step (λ A p q → proposition A (step A p) (step A q))
module TermInduction {ℓ : Level} {n r : Nat} {Γ : G.Con n} (A : G.Ty Γ r) (P : T.Code n → Set ℓ) (proposition : ∀ t → isProp (P t))
  (step : (t : T.Code n) → Source.Has (G.Con.telescope Γ) r (G.Ty.code A) t → P t) =
  TermElim A P step (λ t p q → proposition t (step t p) (step t q))
