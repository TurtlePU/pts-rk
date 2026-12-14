{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRepresentedSubstitution where

-- A represented substitution stores only existential source-code data for
-- its actual variable images. Their use preserves both terms and type codes.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import Cubical.HITs.PropositionalTruncation as Trunc
open Trunc using (∥_∥₁; ∣_∣₁; squash₁)
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryTypeCodes as Types
import CombinatoryRepresentationExistence as Exists
import CombinatoryRealizationSubstitution as Substitution
import CombinatoryAnnotatedOpening as Opening
import CatalogueStages as Stages
import CombinatoryApplication as Application
import SCoherence as Coherence
private module S = A.CatalogueSource

Represented : ∀ {n m} (Ω : S.Context n) (Ψ : S.Context m)
  → C.Sub (S.world Ω) (S.world Ψ) → Set
Represented {n} {m} Ω Ψ σ = ∥ Σ (Fin m → S.Code n)
  (λ ρ → (i : Fin m) → S.Realizes Ω (ρ i) (C.subTm (S.environment Ψ i) σ)) ∥₁

term : ∀ {n m} {Ω : S.Context n} {Ψ : S.Context m}
  {σ : C.Sub (S.world Ω) (S.world Ψ)} {t : C.Tm (S.world Ψ)}
  → Represented Ω Ψ σ → Exists.Coded Ψ t → Exists.Coded Ω (C.subTm t σ)
term {Ω = Ω} {Ψ} {σ} = Trunc.rec2 squash₁
  (λ (ρ , variables) (code , rt) →
    ∣ Opening.replace ρ code , Substitution.replace-realizes Ψ Ω ρ σ variables rt ∣₁)

type : ∀ {n m r} {Ω : S.Context n} {Ψ : S.Context m}
  {σ : C.Sub (S.world Ω) (S.world Ψ)} {A : C.Ty (S.world Ψ) r}
  → Represented Ω Ψ σ → Exists.Encoded Ψ A → Exists.Encoded Ω (C.subTy A σ)
type {σ = σ} represented (q , coded) = Types.substitute-code q σ , term represented coded

identity : ∀ {n} (Ω : S.Context n) → Represented Ω Ω C.id
identity Ω = ∣ S.var , (λ i → subst (S.Realizes Ω (S.var i))
  (sym (C.tm-id (S.environment Ω i))) (S.variable-code i)) ∣₁

empty : ∀ {n} (Ω : S.Context n) → Represented Ω S.empty C.eps
empty Ω = ∣ (λ ()) , (λ ()) ∣₁

compose : ∀ {n m k} {Ω : S.Context n} {Ψ : S.Context m} {Θ : S.Context k}
  {σ : C.Sub (S.world Ψ) (S.world Θ)} {τ : C.Sub (S.world Ω) (S.world Ψ)}
  → Represented Ψ Θ σ → Represented Ω Ψ τ → Represented Ω Θ (C.comp σ τ)
compose {Ω = Ω} {Ψ} {Θ} {σ} {τ} = Trunc.rec2 squash₁
  (λ (ρ , rρ) (ν , rν) → ∣ (λ i → Opening.replace ν (ρ i)) , (λ i →
    subst (S.Realizes Ω (Opening.replace ν (ρ i))) (C.tm-comp (S.environment Θ i) σ τ)
      (Substitution.replace-realizes Ψ Ω ν τ rν (rρ i))) ∣₁)


module Extension {n m : Nat} (Ω : S.Context n) (Ψ : S.Context m) (a : Nat)
  (D : S.Code m) (D′ : C.Tm (S.world Ψ)) (rd : S.Realizes Ψ D D′)
  (pd : C.tyOf D′ ≡ (zero , C.U a)) where
  domain = C.El a D′ pd
  extended = S.extend Ψ a D D′ rd pd

  pair : (σ : C.Sub (S.world Ω) (S.world Ψ)) (x : C.Tm (S.world Ω))
    (px : C.tyOf x ≡ (a , C.subTy domain σ))
    → Represented Ω Ψ σ → Exists.Coded Ω x → Represented Ω extended (C.pair σ x px)
  pair σ x px = Trunc.rec2 squash₁ make
    where
    make : Σ (Fin m → S.Code n) (λ ρ → (i : Fin m)
        → S.Realizes Ω (ρ i) (C.subTm (S.environment Ψ i) σ))
      → Σ (S.Code n) (λ code → S.Realizes Ω code x)
      → Represented Ω extended (C.pair σ x px)
    make (ρ , rρ) (code , rx) = ∣ variables , evidence ∣₁
      where
      variables : Fin (suc m) → S.Code n
      variables i = Stages.fin-cases (λ _ → S.Code n) i code ρ
      here : S.Realizes Ω code (C.subTm (C.q domain) (C.pair σ x px))
      here = subst (S.Realizes Ω code) (sym (Application.q-pair σ x px)) rx
      there : (i : Fin m) → S.Realizes Ω (ρ i)
        (C.subTm (C.subTm (S.environment Ψ i) (C.wk domain)) (C.pair σ x px))
      there i = subst (S.Realizes Ω (ρ i))
        (sym (C.tm-comp (S.environment Ψ i) (C.wk domain) (C.pair σ x px)
          ∙ cong (C.subTm (S.environment Ψ i)) (Coherence.wk-pair σ x px))) (rρ i)
      evidence : (i : Fin (suc m)) → S.Realizes Ω (variables i)
        (C.subTm (S.environment extended i) (C.pair σ x px))
      evidence i = Stages.fin-cases (λ i → S.Realizes Ω (variables i)
        (C.subTm (S.environment extended i) (C.pair σ x px))) i here there

  first : (σ : C.Sub (S.world Ω) (S.world extended))
    → Represented Ω extended σ → Represented Ω Ψ (C.fstS σ)
  first σ = Trunc.rec squash₁ (λ (ρ , rρ) → ∣ (λ i → ρ (fsuc i)) , (λ i →
    subst (S.Realizes Ω (ρ (fsuc i)))
      (C.tm-comp (S.environment Ψ i) (C.wk domain) σ
        ∙ cong (C.subTm (S.environment Ψ i))
          (sym (Coherence.fst-natural C.id σ) ∙ cong C.fstS (C.id-left σ))) (rρ (fsuc i))) ∣₁)

  second : (σ : C.Sub (S.world Ω) (S.world extended))
    → Represented Ω extended σ → Exists.Coded Ω (C.sndS σ)
  second σ = Trunc.rec squash₁ (λ (ρ , rρ) → ∣ ρ fzero ,
    subst (S.Realizes Ω (ρ fzero)) (Coherence.q-sub σ) (rρ fzero) ∣₁)
